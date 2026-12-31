.text
.Lloop:
movq (%rsi), %r11
leal (%rax,%r15), %ecx
movl %eax, %edx
addl $0x8, %eax
vpmovzxdq (%r11,%rcx,4), %ymm0
shlq $0x3, %rdx
vmovdqu (%rbx,%rdx), %ymm1
vpmuludq %ymm0, %ymm2, %ymm0
vpsubq %ymm0, %ymm1, %ymm1
vpcmpgtq %ymm1, %ymm3, %ymm0
vpand %ymm4, %ymm0, %ymm0
vpaddq %ymm1, %ymm0, %ymm0
vmovdqu 0x20(%rbx,%rdx), %ymm1
vmovdqu %ymm0, (%rbx,%rdx)
movq (%rsi), %r11
vpmovzxdq 0x10(%r11,%rcx,4), %ymm0
vpmuludq %ymm0, %ymm2, %ymm0
vpsubq %ymm0, %ymm1, %ymm1
vpcmpgtq %ymm1, %ymm3, %ymm0
vpand %ymm4, %ymm0, %ymm0
vpaddq %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, 0x20(%rbx,%rdx)
cmpl %r9d, %eax
jb .Lloop
