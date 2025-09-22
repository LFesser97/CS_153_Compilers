(* X86lite Simulator *)

(* See the documentation in the X86lite specification, available on the 
   course web pages, for a detailed explanation of the instruction
   semantics.
*)

open X86

(* simulator machine state -------------------------------------------------- *)

let mem_bot = 0x400000L          (* lowest valid address *)
let mem_top = 0x410000L          (* one past the last byte in memory *)
let mem_size = Int64.to_int (Int64.sub mem_top mem_bot)
let nregs = 17                   (* including Rip *)
let ins_size = 8L                (* assume we have a 8-byte encoding *)
let exit_addr = 0xfdeadL         (* halt when m.regs(%rip) = exit_addr *)

(* Your simulator should raise this exception if it tries to read from or
   store to an address not within the valid address space. *)
exception X86lite_segfault

(* The simulator memory maps addresses to symbolic bytes.  Symbolic
   bytes are either actual data indicated by the Byte constructor or
   'symbolic instructions' that take up eight bytes for the purposes of
   layout.

   The symbolic bytes abstract away from the details of how
   instructions are represented in memory.  Each instruction takes
   exactly eight consecutive bytes, where the first byte InsB0 stores
   the actual instruction, and the next sevent bytes are InsFrag
   elements, which aren't valid data.

   For example, the two-instruction sequence:
        at&t syntax             ocaml syntax
      movq %rdi, (%rsp)       Movq,  [~%Rdi; Ind2 Rsp]
      decq %rdi               Decq,  [~%Rdi]

   is represented by the following elements of the mem array (starting
   at address 0x400000):

       0x400000 :  InsB0 (Movq,  [~%Rdi; Ind2 Rsp])
       0x400001 :  InsFrag
       0x400002 :  InsFrag
       0x400003 :  InsFrag
       0x400004 :  InsFrag
       0x400005 :  InsFrag
       0x400006 :  InsFrag
       0x400007 :  InsFrag
       0x400008 :  InsB0 (Decq,  [~%Rdi])
       0x40000A :  InsFrag
       0x40000B :  InsFrag
       0x40000C :  InsFrag
       0x40000D :  InsFrag
       0x40000E :  InsFrag
       0x40000F :  InsFrag
       0x400010 :  InsFrag
*)
type sbyte = InsB0 of ins       (* 1st byte of an instruction *)
           | InsFrag            (* 2nd - 8th bytes of an instruction *)
           | Byte of char       (* non-instruction byte *)

(* memory maps addresses to symbolic bytes *)
type mem = sbyte array

(* Flags for condition codes *)
type flags = { mutable fo : bool
             ; mutable fs : bool
             ; mutable fz : bool
             }

(* Register files *)
type regs = int64 array

(* Complete machine state *)
type mach = { flags : flags
            ; regs : regs
            ; mem : mem
            }

(* simulator helper functions ----------------------------------------------- *)

(* The index of a register in the regs array *)
let rind : reg -> int = function
  | Rip -> 16
  | Rax -> 0  | Rbx -> 1  | Rcx -> 2  | Rdx -> 3
  | Rsi -> 4  | Rdi -> 5  | Rbp -> 6  | Rsp -> 7
  | R08 -> 8  | R09 -> 9  | R10 -> 10 | R11 -> 11
  | R12 -> 12 | R13 -> 13 | R14 -> 14 | R15 -> 15

(* Helper functions for reading/writing sbytes *)

(* Convert an int64 to its sbyte representation *)
let sbytes_of_int64 (i:int64) : sbyte list =
  let open Char in 
  let open Int64 in
  List.map (fun n -> Byte (shift_right i n |> logand 0xffL |> to_int |> chr))
           [0; 8; 16; 24; 32; 40; 48; 56]

(* Convert an sbyte representation to an int64 *)
let int64_of_sbytes (bs:sbyte list) : int64 =
  let open Char in
  let open Int64 in
  let f b i = match b with
    | Byte c -> logor (shift_left i 8) (c |> code |> of_int)
    | _ -> 0L
  in
  List.fold_right f bs 0L

(* Convert a string to its sbyte representation *)
let sbytes_of_string (s:string) : sbyte list =
  let rec loop acc = function
    | i when i < 0 -> acc
    | i -> loop (Byte s.[i]::acc) (pred i)
  in
  loop [Byte '\x00'] @@ String.length s - 1

(* Serialize an instruction to sbytes *)
let sbytes_of_ins (op, args:ins) : sbyte list =
  let check = function
    | Imm (Lbl _) | Ind1 (Lbl _) | Ind3 (Lbl _, _) -> 
      invalid_arg "sbytes_of_ins: tried to serialize a label!"
    | _ -> ()
  in
  List.iter check args;
  [InsB0 (op, args); InsFrag; InsFrag; InsFrag;
   InsFrag; InsFrag; InsFrag; InsFrag]

(* Serialize a data element to sbytes *)
let sbytes_of_data : data -> sbyte list = function
  | Quad (Lit i) -> sbytes_of_int64 i
  | Asciz s -> sbytes_of_string s
  | Quad (Lbl _) -> invalid_arg "sbytes_of_data: tried to serialize a label!"


(* It might be useful to toggle printing of intermediate states of your 
   simulator. Our implementation uses this mutable flag to turn on/off
   printing.  For instance, you might write something like:

     [if !debug_simulator then print_endline @@ string_of_ins u; ...]

*)
let debug_simulator = ref false

(* Interpret a condition code with respect to the given flags. *)

let interp_cnd {fo; fs; fz} : cnd -> bool = function
  | Eq -> fz
  | Neq -> not fz
  | Gt -> not fz && (fs = fo)
  | Ge -> fs = fo
  | Lt -> fs <> fo
  | Le -> fz || (fs <> fo)


(* Maps an X86lite address into Some OCaml array index,
   or None if the address is not within the legal address space. *)
let map_addr (addr:quad) : int option =
  if addr >= mem_bot && addr < mem_top then
    Some (Int64.to_int (Int64.sub addr mem_bot))
  else
    None

(* Helper functions for step implementation *)

(* Helper function to extract literal value from imm *)
let imm_to_quad : imm -> int64 = function
  | Lit i -> i
  | Lbl _ -> raise (Invalid_argument "Labels should be resolved by assembler")

(* Evaluates an operand to get its value *)
let eval_operand (m:mach) : operand -> int64 = function
  | Imm i -> imm_to_quad i
  | Reg r -> m.regs.(rind r)
  | Ind1 i -> 
      let addr = imm_to_quad i in
      (match map_addr addr with
       | Some idx -> int64_of_sbytes (Array.to_list (Array.sub m.mem idx 8))
       | None -> raise X86lite_segfault)
  | Ind2 r -> 
      let addr = m.regs.(rind r) in
      (match map_addr addr with
       | Some idx -> int64_of_sbytes (Array.to_list (Array.sub m.mem idx 8))
       | None -> raise X86lite_segfault)
  | Ind3 (i, r) -> 
      let addr = Int64.add (imm_to_quad i) (m.regs.(rind r)) in
      (match map_addr addr with
       | Some idx -> int64_of_sbytes (Array.to_list (Array.sub m.mem idx 8))
       | None -> raise X86lite_segfault)

(* Computes the memory address for indirect operands *)
let addr_of_operand (m:mach) : operand -> int64 option = function
  | Ind1 i -> Some (imm_to_quad i)
  | Ind2 r -> Some (m.regs.(rind r))
  | Ind3 (i, r) -> Some (Int64.add (imm_to_quad i) (m.regs.(rind r)))
  | _ -> None

(* Reads 8 bytes from memory at given address *)
let read_mem (m:mach) (addr:int64) : int64 =
  match map_addr addr with
  | Some idx -> int64_of_sbytes (Array.to_list (Array.sub m.mem idx 8))
  | None -> raise X86lite_segfault

(* Writes 8 bytes to memory at given address *)
let write_mem (m:mach) (addr:int64) (value:int64) : unit =
  match map_addr addr with
  | Some idx -> 
      let bytes = sbytes_of_int64 value in
      Array.blit (Array.of_list bytes) 0 m.mem idx 8
  | None -> raise X86lite_segfault

(* Sets condition flags based on a result value *)
let set_flags (m:mach) (result:int64) : unit =
  m.flags.fz <- (result = 0L);
  m.flags.fs <- (result < 0L);
  m.flags.fo <- false

(* Sets condition flags for addition operations *)
let set_flags_add (m:mach) (src1:int64) (src2:int64) : unit =
  let result = Int64.add src1 src2 in
  m.flags.fz <- (result = 0L);
  m.flags.fs <- (result < 0L);
  (* Overflow occurs when src1 and src2 have the same sign and result has different sign *)
  m.flags.fo <- (src1 < 0L) = (src2 < 0L) && (result < 0L) <> (src1 < 0L)

(* Sets condition flags for subtraction operations *)
let set_flags_sub (m:mach) (src1:int64) (src2:int64) : unit =
  let result = Int64.sub src2 src1 in
  m.flags.fz <- (result = 0L);
  m.flags.fs <- (result < 0L);
  (* Overflow occurs when src1 and src2 have different signs and result has different sign than src2 *)
  m.flags.fo <- (src1 < 0L) <> (src2 < 0L) && (result < 0L) <> (src2 < 0L)

(* Sets condition flags for multiplication operations *)
let set_flags_mul (m:mach) (src1:int64) (src2:int64) : unit =
  let result = Int64.mul src1 src2 in
  m.flags.fz <- (result = 0L);
  m.flags.fs <- (result < 0L);
  (* Overflow occurs when the result doesn't fit in 64 bits *)
  let expected = Int64_overflow.mul src1 src2 in
  m.flags.fo <- expected.overflow

(* Fetches the instruction at %rip and advances %rip *)
let fetch_ins (m:mach) : ins =
  let rip = m.regs.(rind Rip) in
  match map_addr rip with
  | Some idx ->
      (match m.mem.(idx) with
       | InsB0 (op, args) -> 
           m.regs.(rind Rip) <- Int64.add rip ins_size;
           (op, args)
       | _ -> raise X86lite_segfault)
  | None -> raise X86lite_segfault

(* Gets memory address for writable operands *)
let get_operand_location (m:mach) : operand -> int64 option = function
  | Reg _ -> None  (* Registers are handled directly *)
  | Ind1 i -> Some (imm_to_quad i)
  | Ind2 r -> Some (m.regs.(rind r))
  | Ind3 (i, r) -> Some (Int64.add (imm_to_quad i) (m.regs.(rind r)))
  | Imm _ -> None  (* Immediate values are not writable *)

(* Sets value to operand (register or memory) *)
let set_operand_value (m:mach) (op:operand) (value:int64) : unit =
  match op with
  | Reg r -> m.regs.(rind r) <- value
  | Ind1 i -> write_mem m (imm_to_quad i) value
  | Ind2 r -> write_mem m (m.regs.(rind r)) value
  | Ind3 (i, r) -> write_mem m (Int64.add (imm_to_quad i) (m.regs.(rind r))) value
  | Imm _ -> raise (Invalid_argument "Cannot write to immediate value")

(* Simulates one step of the machine:
    - fetch the instruction at %rip
    - compute the source and/or destination information from the operands
    - simulate the instruction semantics
    - update the registers and/or memory appropriately
    - set the condition flags
*)
let step (m:mach) : unit =
  let (op, args) = fetch_ins m in
  match op with
  (* Data movement instructions *)
  | Movq -> 
      (match args with
       | [src; dst] -> 
           let value = eval_operand m src in
           set_operand_value m dst value
       | _ -> raise (Invalid_argument "Movq requires exactly 2 operands"))
  
  | Leaq ->
      (match args with
       | [src; dst] ->
           (match addr_of_operand m src with
            | Some addr -> set_operand_value m dst addr
            | None -> raise (Invalid_argument "Leaq source must be indirect addressing"))
       | _ -> raise (Invalid_argument "Leaq requires exactly 2 operands"))
  
  (* Stack operations *)
  | Pushq ->
      (match args with
       | [src] ->
           let value = eval_operand m src in
           m.regs.(rind Rsp) <- Int64.sub (m.regs.(rind Rsp)) 8L;
           write_mem m (m.regs.(rind Rsp)) value
       | _ -> raise (Invalid_argument "Pushq requires exactly 1 operand"))
  
  | Popq ->
      (match args with
       | [dst] ->
           let value = read_mem m (m.regs.(rind Rsp)) in
           set_operand_value m dst value;
           m.regs.(rind Rsp) <- Int64.add (m.regs.(rind Rsp)) 8L
       | _ -> raise (Invalid_argument "Popq requires exactly 1 operand"))
  
  (* Unary arithmetic instructions *)
  | Incq ->
      (match args with
       | [dst] ->
           let value = eval_operand m dst in
           let result = Int64.add value 1L in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Incq requires exactly 1 operand"))
  
  | Decq ->
      (match args with
       | [dst] ->
           let value = eval_operand m dst in
           let result = Int64.sub value 1L in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Decq requires exactly 1 operand"))
  
  | Negq ->
      (match args with
       | [dst] ->
           let value = eval_operand m dst in
           let result = Int64.neg value in
           set_operand_value m dst result;
           set_flags m result;
           (* Special overflow handling for negation *)
           m.flags.fo <- (value = Int64.min_int)
       | _ -> raise (Invalid_argument "Negq requires exactly 1 operand"))
  
  | Notq ->
      (match args with
       | [dst] ->
           let value = eval_operand m dst in
           let result = Int64.lognot value in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Notq requires exactly 1 operand"))
  
  (* Binary arithmetic instructions *)
  | Addq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.add dst_val src_val in
           set_operand_value m dst result;
           set_flags_add m dst_val src_val
       | _ -> raise (Invalid_argument "Addq requires exactly 2 operands"))
  
  | Subq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.sub dst_val src_val in
           set_operand_value m dst result;
           set_flags_sub m src_val dst_val
       | _ -> raise (Invalid_argument "Subq requires exactly 2 operands"))
  
  | Imulq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.mul dst_val src_val in
           set_operand_value m dst result;
           set_flags_mul m dst_val src_val
       | _ -> raise (Invalid_argument "Imulq requires exactly 2 operands"))
  
  (* Logical instructions *)
  | Xorq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.logxor dst_val src_val in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Xorq requires exactly 2 operands"))
  
  | Orq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.logor dst_val src_val in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Orq requires exactly 2 operands"))
  
  | Andq ->
      (match args with
       | [src; dst] ->
           let src_val = eval_operand m src in
           let dst_val = eval_operand m dst in
           let result = Int64.logand dst_val src_val in
           set_operand_value m dst result;
           set_flags m result
       | _ -> raise (Invalid_argument "Andq requires exactly 2 operands"))
  
  (* Shift instructions *)
  | Shlq | Sarq | Shrq ->
      (match args with
       | [Imm (Lit shift_count); dst] when shift_count >= 0L && shift_count < 64L ->
           let dst_val = eval_operand m dst in
           let result = match op with
             | Shlq -> Int64.shift_left dst_val (Int64.to_int shift_count)
             | Sarq -> Int64.shift_right dst_val (Int64.to_int shift_count)
             | Shrq -> Int64.shift_right_logical dst_val (Int64.to_int shift_count)
             | _ -> assert false
           in
           set_operand_value m dst result;
           set_flags m result
       | [Reg Rcx; dst] ->
           let shift_count = m.regs.(rind Rcx) in
           if shift_count >= 0L && shift_count < 64L then
             let dst_val = eval_operand m dst in
             let result = match op with
               | Shlq -> Int64.shift_left dst_val (Int64.to_int shift_count)
               | Sarq -> Int64.shift_right dst_val (Int64.to_int shift_count)
               | Shrq -> Int64.shift_right_logical dst_val (Int64.to_int shift_count)
               | _ -> assert false
             in
             set_operand_value m dst result;
             set_flags m result
           else
             raise (Invalid_argument "Invalid shift count")
       | _ -> raise (Invalid_argument "Shift instructions require shift count and destination"))
  
  (* Comparison instruction *)
  | Cmpq ->
      (match args with
       | [src1; src2] ->
           let val1 = eval_operand m src1 in
           let val2 = eval_operand m src2 in
           set_flags_sub m val1 val2
       | _ -> raise (Invalid_argument "Cmpq requires exactly 2 operands"))
  
  (* Conditional set instruction *)
  | Set cnd ->
      (match args with
       | [dst] ->
           let value = if interp_cnd m.flags cnd then 1L else 0L in
           set_operand_value m dst value
       | _ -> raise (Invalid_argument "Set requires exactly 1 operand"))
  
  (* Jump instructions *)
  | Jmp ->
      (match args with
       | [target] ->
           let addr = eval_operand m target in
           m.regs.(rind Rip) <- addr
       | _ -> raise (Invalid_argument "Jmp requires exactly 1 operand"))
  
  | J cnd ->
      (match args with
       | [target] ->
           if interp_cnd m.flags cnd then
             let addr = eval_operand m target in
             m.regs.(rind Rip) <- addr
       | _ -> raise (Invalid_argument "J requires exactly 1 operand"))
  
  (* Call and return instructions *)
  | Callq ->
      (match args with
       | [target] ->
           let addr = eval_operand m target in
           (* Push return address *)
           m.regs.(rind Rsp) <- Int64.sub (m.regs.(rind Rsp)) 8L;
           write_mem m (m.regs.(rind Rsp)) (m.regs.(rind Rip));
           (* Jump to target *)
           m.regs.(rind Rip) <- addr
       | _ -> raise (Invalid_argument "Callq requires exactly 1 operand"))
  
  | Retq ->
      (match args with
       | [] ->
           (* Pop return address *)
           let return_addr = read_mem m (m.regs.(rind Rsp)) in
           m.regs.(rind Rsp) <- Int64.add (m.regs.(rind Rsp)) 8L;
           (* Jump to return address *)
           m.regs.(rind Rip) <- return_addr
       | _ -> raise (Invalid_argument "Retq requires no operands"))

(* Runs the machine until the rip register reaches a designated
   memory address. Returns the contents of %rax when the 
   machine halts. *)
let run (m:mach) : int64 = 
  while m.regs.(rind Rip) <> exit_addr do step m done;
  m.regs.(rind Rax)

(* assembling and linking --------------------------------------------------- *)

(* A representation of the executable *)
type exec = { entry    : quad              (* address of the entry point *)
            ; text_pos : quad              (* starting address of the code *)
            ; data_pos : quad              (* starting address of the data *)
            ; text_seg : sbyte list        (* contents of the text segment *)
            ; data_seg : sbyte list        (* contents of the data segment *)
            }

(* Assemble should raise this when a label is used but not defined *)
exception Undefined_sym of lbl

(* Assemble should raise this when a label is defined more than once *)
exception Redefined_sym of lbl

(* Convert an X86 program into an object file:
   - separate the text and data segments
   - compute the size of each segment
      Note: the size of an Asciz string section is (1 + the string length)
            due to the null terminator

   - resolve the labels to concrete addresses and 'patch' the instructions to 
     replace Lbl values with the corresponding Imm values.

   - the text segment starts at the lowest address
   - the data segment starts after the text segment

  HINT: List.fold_left and List.fold_right are your friends.
 *)
let assemble (p:prog) : exec =
  (* Separate text and data segments *)
  let text_seg = List.fold_left (fun acc elem ->
    match elem.asm with
    | Text ins_list -> acc @ ins_list
    | Data _ -> acc
  ) [] p in
  
  let data_seg = List.fold_left (fun acc elem ->
    match elem.asm with
    | Text _ -> acc
    | Data data_list -> acc @ data_list
  ) [] p in
  
  (* Calculate sizes - each instruction is 8 bytes *)
  let text_size = List.length text_seg * 8 in
  
  let data_size = List.fold_left (fun acc d ->
    acc + (match d with
           | Asciz s -> String.length s + 1  (* +1 for null terminator *)
           | Quad _ -> 8)
  ) 0 data_seg in
  
  (* Build label table from program structure *)
  let rec build_labels (p:prog) (offset:int) (labels:(lbl * int) list) : (lbl * int) list =
    match p with
    | [] -> labels
    | elem :: rest ->
        (* Detect duplicate labels *)
        let () = if List.mem_assoc elem.lbl labels then raise (Redefined_sym elem.lbl) in
        let new_labels = (elem.lbl, offset) :: labels in
        let elem_size = match elem.asm with
          | Text ins_list -> List.length ins_list * 8
          | Data data_list -> List.fold_left (fun acc d ->
              acc + (match d with
                     | Asciz s -> String.length s + 1
                     | Quad _ -> 8)
            ) 0 data_list
        in
        build_labels rest (offset + elem_size) new_labels
  in
  let labels = build_labels p 0x400000 [] in

  (* Determine entry point: must be label "main" *)
  let entry_addr =
    match List.assoc_opt "main" labels with
    | Some addr -> Int64.of_int addr
    | None -> raise (Undefined_sym "main")
  in
  
  (* Resolve labels in instructions *)
  let resolve_labels (labels:(lbl * int) list) (op:operand) : operand =
    match op with
    | Imm (Lbl l) ->
        (match List.assoc_opt l labels with
         | Some addr -> Imm (Lit (Int64.of_int addr))
         | None -> raise (Undefined_sym l))
    | Ind1 (Lbl l) ->
        (match List.assoc_opt l labels with
         | Some addr -> Ind1 (Lit (Int64.of_int addr))
         | None -> raise (Undefined_sym l))
    | Ind3 (Lbl l, r) ->
        (match List.assoc_opt l labels with
         | Some addr -> Ind3 (Lit (Int64.of_int addr), r)
         | None -> raise (Undefined_sym l))
    | _ -> op
  in
  
  let resolve_ins_labels (labels:(lbl * int) list) ((op, args):(opcode * operand list)) : (opcode * operand list) =
    (op, List.map (resolve_labels labels) args)
  in
  
  let resolved_text = List.map (resolve_ins_labels labels) text_seg in
  
  (* Serialize text segment to bytes - each instruction is 8 bytes: 1 InsB0 + 7 InsFrag *)
  let ins_to_bytes ((op, args):(opcode * operand list)) : sbyte list =
    [InsB0 (op, args); InsFrag; InsFrag; InsFrag; InsFrag; InsFrag; InsFrag; InsFrag]
  in
  
  let text_bytes = List.flatten (List.map ins_to_bytes resolved_text) in
  
  (* Serialize data segment to bytes *)
  let data_to_bytes (labels:(lbl * int) list) (d:data) : sbyte list =
    match d with
    | Asciz s -> 
        let bytes = ref [] in
        for i = 0 to String.length s - 1 do
          bytes := !bytes @ [Byte s.[i]]
        done;
        !bytes @ [Byte '\000'] (* null terminator *)
    | Quad (Lit i) ->
        let bytes = ref [] in
        for j = 0 to 7 do
          bytes := !bytes @ [Byte (Char.chr (Int64.to_int (Int64.logand (Int64.shift_right i (j * 8)) 0xFFL) land 0xFF))]
        done;
        !bytes
    | Quad (Lbl l) ->
        (match List.assoc_opt l labels with
         | Some addr -> 
             let bytes = ref [] in
             for j = 0 to 7 do
               bytes := !bytes @ [Byte (Char.chr (Int64.to_int (Int64.logand (Int64.shift_right (Int64.of_int addr) (j * 8)) 0xFFL) land 0xFF))]
             done;
             !bytes
         | None -> raise (Undefined_sym l))
  in
  
  let data_bytes = List.flatten (List.map (data_to_bytes labels) data_seg) in
  
  (* Create executable *)
  { entry = entry_addr;  (* entry point is address of label "main" *)
    text_pos = 0x400000L;  (* text segment starts here *)
    data_pos = Int64.add 0x400000L (Int64.of_int text_size);  (* data segment starts after text *)
    text_seg = text_bytes;
    data_seg = data_bytes }

(* Convert an object file into an executable machine state. 
    - allocate the mem array
    - set up the memory state by writing the symbolic bytes to the 
      appropriate locations 
    - create the inital register state
      - initialize rip to the entry point address
      - initializes rsp to the last word in memory 
      - the other registers are initialized to 0
    - the condition code flags start as 'false'

  Hint: The Array.make, Array.blit, and Array.of_list library functions 
  may be of use.
*)
let load {entry; text_pos; data_pos; text_seg; data_seg} : mach = 
  (* Allocate the memory array *)
  let mem = Array.make mem_size (Byte '\x00') in
  
  (* Convert text_pos and data_pos to array indices *)
  let text_start = Int64.to_int (Int64.sub text_pos mem_bot) in
  let data_start = Int64.to_int (Int64.sub data_pos mem_bot) in
  
  (* Write text segment to memory *)
  let text_array = Array.of_list text_seg in
  Array.blit text_array 0 mem text_start (Array.length text_array);
  
  (* Write data segment to memory *)
  let data_array = Array.of_list data_seg in
  Array.blit data_array 0 mem data_start (Array.length data_array);
  
  (* Store exit address at the top of the stack (last 8 bytes of memory) *)
  let exit_bytes = ref [] in
  for j = 0 to 7 do
    exit_bytes := !exit_bytes @ [Byte (Char.chr (Int64.to_int (Int64.logand (Int64.shift_right exit_addr (j * 8)) 0xFFL) land 0xFF))]
  done;
  let exit_array = Array.of_list !exit_bytes in
  Array.blit exit_array 0 mem (mem_size - 8) 8;
  
  (* Initialize registers *)
  let regs = Array.make 17 0L in
  regs.(rind Rip) <- entry;  (* Initialize rip to the entry point address *)
  regs.(rind Rsp) <- Int64.sub mem_top 8L;  (* Initialize rsp to the last word in memory *)
  (* Other registers are already initialized to 0L by Array.make *)
  
  (* Initialize condition code flags to false *)
  let flags = { fo = false; fs = false; fz = false } in
  
  (* Create and return the machine state *)
  { flags = flags; regs = regs; mem = mem }
