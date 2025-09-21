open X86

let factorial_rec n = [ 
  text "fac"
    [ Subq,  [~$8; ~%Rsp]
    ; Cmpq,  [~$1; ~%Rdi]
    ; J Le,  [~$$"exit"]
    ; Movq,  [~%Rdi; Ind2 Rsp]
    ; Decq,  [~%Rdi]
    ; Callq, [~$$"fac"]
    ; Imulq, [Ind2 Rsp; ~%Rax]
    ; Addq,  [~$8; ~%Rsp]
    ; Retq,  []
    ]
  ; text "exit"
    [ Movq,  [~$1; ~%Rax]
    ; Addq,  [~$8; ~%Rsp]
    ; Retq,  [] 
    ]
  ; gtext "main"
    [ Movq,  [~$n; ~%Rdi]
    ; Callq, [~$$"fac"]
    ; Retq,  []
    ]
]

let () = 
  let exec = assemble (factorial_rec 6) in
  Printf.printf "Entry: 0x%Lx\n" exec.entry;
  Printf.printf "Text pos: 0x%Lx\n" exec.text_pos;
  Printf.printf "Data pos: 0x%Lx\n" exec.data_pos;
  Printf.printf "Text seg length: %d\n" (List.length exec.text_seg);
  Printf.printf "Data seg length: %d\n" (List.length exec.data_seg)
