namespace Cpp2IL.Core.InstructionSets;

// Complete native compiler/runtime protocols. Call identities are bound separately.
internal static class X86InterfaceInvokerTemplates
{
    internal const string Invoker = """
push rbx
sub rsp,20h
mov rbx,r8
xor eax,eax
movzx r8d,cx
mov r11,[rbx]
movzx r10d,word ptr [r11+12Ah]
cmp ax,r10w
jae short 0000000000000045h
mov r9,[r11+0B0h]
nop word ptr [rax+rax]
movzx ecx,ax
add rcx,rcx
cmp [r9+rcx*8],rdx
je short 000000000000005Fh
inc ax
cmp ax,r10w
jb short 0000000000000030h
mov rcx,rbx
call 0
mov rcx,rbx
mov r8,[rax]
mov rdx,[rax+8]
add rsp,20h
pop rbx
jmp r8
movzx ecx,ax
add rcx,rcx
mov eax,[r9+rcx*8+8]
mov rcx,rbx
add eax,r8d
cdqe
shl rax,4
add rax,138h
add rax,r11
mov r8,[rax]
mov rdx,[rax+8]
add rsp,20h
pop rbx
jmp r8
""";

    internal const string SlowLookup = """
mov [rsp+8],rbx
mov [rsp+10h],rbp
mov [rsp+18h],rsi
push rdi
sub rsp,20h
mov rdi,[rcx]
mov rbx,rcx
mov rcx,rdi
movzx esi,r8w
mov rbp,rdx
call 0
test rax,rax
jne short 0000000000000064h
test byte ptr [rdi+133h],10h
je short 0000000000000079h
cmp [rbx+10h],rax
je short 0000000000000079h
movzx r8d,si
mov rdx,rbp
mov rcx,rbx
call 0
mov rbx,rax
test rax,rax
je short 0000000000000079h
mov rcx,[rax+8]
mov rcx,[rcx+20h]
call 0
mov rax,rbx
mov rbx,[rsp+30h]
mov rbp,[rsp+38h]
mov rsi,[rsp+40h]
add rsp,20h
pop rdi
ret
movzx r8d,si
mov rdx,rbp
mov rcx,rdi
call 0
int 3
""";

    internal const string VirtualMethodApi = """
push rbx
sub rsp,20h
movzx eax,word ptr [rdx+4Ch]
mov rbx,rdx
mov r10,rcx
test al,20h
jne near ptr 00000000000000E8h
test al,40h
je near ptr 00000000000000E8h
mov rdx,[rdx+20h]
test byte ptr [rdx+114h],20h
jne short 000000000000004Dh
movzx eax,byte ptr [rdx+2Ah]
cmp al,13h
je short 000000000000004Dh
cmp al,1Eh
je short 000000000000004Dh
movzx ecx,word ptr [rbx+50h]
mov rax,[r10]
add rcx,14h
add rcx,rcx
mov r8,[rax+rcx*8]
jmp short 0000000000000096h
mov r11,[rcx]
xor ecx,ecx
movzx r8d,word ptr [r11+12Ah]
cmp cx,r8w
jae short 0000000000000085h
mov r9,[r11+0B0h]
nop word ptr [rax+rax]
movzx eax,cx
add rax,rax
cmp [r9+rax*8],rdx
je short 00000000000000BDh
inc cx
cmp cx,r8w
jb short 0000000000000070h
movzx r8d,word ptr [rbx+50h]
mov rcx,r10
call 0
mov r8,[rax+8]
movzx eax,byte ptr [rbx+53h]
test al,2
je short 00000000000000DFh
test al,1
jne short 00000000000000DFh
mov rax,[rbx+40h]
cmp qword ptr [rax+10h],0
je short 00000000000000DFh
mov rdx,rbx
mov rcx,r8
add rsp,20h
pop rbx
jmp near ptr 0FFFFFFFFFFFFA830h
movzx eax,word ptr [rbx+50h]
movzx ecx,cx
add rcx,rcx
mov ecx,[r9+rcx*8+8]
add eax,ecx
cdqe
shl rax,4
add rax,138h
add rax,r11
jmp short 0000000000000092h
mov rax,r8
add rsp,20h
pop rbx
ret
mov rax,rbx
add rsp,20h
pop rbx
ret
""";

}
