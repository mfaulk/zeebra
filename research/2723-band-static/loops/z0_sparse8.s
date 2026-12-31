.text
.Lloop:
movl (%rax,%rsi,4), %edi
shlq $0x6, %rdi
vpbroadcastd (%r11,%rsi,4), %ymm5
vpmuludq %ymm0, %ymm5, %ymm6
vpaddq (%rdx,%rdi), %ymm6, %ymm6
vpxor %ymm4, %ymm6, %ymm7
vpcmpgtq %ymm3, %ymm7, %ymm7
vpsubq %ymm2, %ymm6, %ymm8
vpblendvb %ymm7, %ymm8, %ymm6, %ymm6
vmovdqa %ymm6, (%rdx,%rdi)
vpmuludq %ymm1, %ymm5, %ymm5
vpaddq 0x20(%rdx,%rdi), %ymm5, %ymm5
vpxor %ymm4, %ymm5, %ymm6
vpcmpgtq %ymm3, %ymm6, %ymm6
vpsubq %ymm2, %ymm5, %ymm7
vpblendvb %ymm6, %ymm7, %ymm5, %ymm5
incq %rsi
vmovdqa %ymm5, 0x20(%rdx,%rdi)
cmpq %rsi, %rcx
jne .Lloop
