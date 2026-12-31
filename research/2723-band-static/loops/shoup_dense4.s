.text
.Lloop:
vmovd 0x4(%r8,%r9,8), %xmm4
vmovd (%r8,%r9,8), %xmm5
vinserti128 $0x1, %xmm4, %ymm5, %ymm4
vpshufd $0x0, %ymm4, %ymm4
vpmulld %ymm4, %ymm1, %ymm5
vpmuludq %ymm2, %ymm4, %ymm6
vpsrlq $0x20, %ymm6, %ymm6
vpmuludq %ymm3, %ymm4, %ymm4
vpblendd $0xaa, %ymm4, %ymm6, %ymm4
vpmulld %ymm0, %ymm4, %ymm4
incq %r9
vpsubd %ymm4, %ymm5, %ymm4
vpsubd %ymm0, %ymm4, %ymm5
vpminud %ymm5, %ymm4, %ymm4
vpaddd (%rdx), %ymm4, %ymm4
vpsubd %ymm0, %ymm4, %ymm5
vpminud %ymm5, %ymm4, %ymm4
vmovdqa %ymm4, (%rdx)
addq $0x20, %rdx
cmpq %r9, %rax
jne .Lloop
