.text
.Lloop:
vpbroadcastd (%rdx,%rsi), %ymm4
vpmulld %ymm0, %ymm4, %ymm5
vpmuludq %ymm1, %ymm4, %ymm6
vpsrlq $0x20, %ymm6, %ymm6
vpmuludq %ymm2, %ymm4, %ymm4
vpblendd $0xaa, %ymm4, %ymm6, %ymm4
vpmulld %ymm3, %ymm4, %ymm4
vpsubd %ymm4, %ymm5, %ymm4
vpsubd %ymm3, %ymm4, %ymm5
vpminud %ymm5, %ymm4, %ymm4
vpaddd (%rcx,%rsi,8), %ymm4, %ymm4
vpsubd %ymm3, %ymm4, %ymm5
vpminud %ymm5, %ymm4, %ymm4
vmovdqa %ymm4, (%rcx,%rsi,8)
addq $0x4, %rsi
cmpq %rsi, %rax
jne .Lloop
