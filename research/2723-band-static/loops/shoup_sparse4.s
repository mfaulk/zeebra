.text
.Lloop:
movl (%r11,%rdi,8), %r8d
movl 0x4(%r11,%rdi,8), %r9d
shlq $0x4, %r8
shlq $0x4, %r9
vmovdqu (%rdx,%r8), %xmm4
vinserti128 $0x1, (%rdx,%r9), %ymm4, %ymm4
vmovd 0x4(%r10,%rdi,8), %xmm5
vmovd (%r10,%rdi,8), %xmm6
vinserti128 $0x1, %xmm5, %ymm6, %ymm5
vpshufd $0x0, %ymm5, %ymm5
vpmulld %ymm5, %ymm1, %ymm6
vpmuludq %ymm2, %ymm5, %ymm7
vpsrlq $0x20, %ymm7, %ymm7
vpmuludq %ymm3, %ymm5, %ymm5
vpblendd $0xaa, %ymm5, %ymm7, %ymm5
vpmulld %ymm0, %ymm5, %ymm5
vpsubd %ymm5, %ymm6, %ymm5
vpsubd %ymm0, %ymm5, %ymm6
vpminud %ymm6, %ymm5, %ymm5
vpaddd %ymm4, %ymm5, %ymm4
vpsubd %ymm0, %ymm4, %ymm5
vpminud %ymm5, %ymm4, %ymm4
vmovdqu %xmm4, (%rdx,%r8)
incq %rdi
vextracti128 $0x1, %ymm4, (%rdx,%r9)
cmpq %rdi, %rcx
jne .Lloop
