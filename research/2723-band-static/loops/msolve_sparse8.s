.text
.Lloop:
vpbroadcastd (%r9,%rdx), %ymm0
movl 0x18(%r8,%rdx), %eax
addq $0x4, %rdx
shlq $0x5, %rax
vpmuludq %ymm0, %ymm7, %ymm8
vpmuludq %ymm0, %ymm5, %ymm1
vpmulld %ymm6, %ymm0, %ymm0
vpsrlq $0x20, %ymm1, %ymm1
vpblendd $0xaa, %ymm8, %ymm1, %ymm1
vpmulld %ymm2, %ymm1, %ymm1
vpsubd %ymm1, %ymm0, %ymm0
vpsubd %ymm2, %ymm0, %ymm1
vpminud %ymm1, %ymm0, %ymm0
vmovdqu (%r13,%rax), %ymm1
vpsubd %ymm0, %ymm1, %ymm0
vpaddd %ymm2, %ymm0, %ymm1
vpminud %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, (%r13,%rax)
cmpq %rdx, %rcx
jne .Lloop
