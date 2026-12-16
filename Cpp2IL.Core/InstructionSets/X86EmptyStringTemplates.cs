namespace Cpp2IL.Core.InstructionSets;

// Audited native instruction templates for the empty-string path. Calls and
// RIP-relative data references are bound independently by the protocol proof.
internal static class X86EmptyStringTemplates
{
    internal const string NewLength = """
mov [rsp+8],rbx
mov [rsp+10h],rsi
push rdi
sub rsp,40h
mov r8d,edx
mov rdx,rcx
lea rcx,[rsp+20h]
call 0
nop
mov rbx,[rsp+30h]
lea rdi,[rsp+20h]
cmp qword ptr [rsp+38h],8
cmovae rdi,[rsp+20h]
mov ecx,ebx
call 0
mov rsi,rax
movsxd r8,ebx
add r8,r8
lea rcx,[rax+14h]
mov rdx,rdi
call 0
nop
mov rdx,[rsp+38h]
cmp rdx,8
jb short 0000000000000092h
lea rdx,[rdx*2+2]
mov rcx,[rsp+20h]
cmp rdx,1000h
jb short 000000000000008Ch
add rdx,27h
mov r8,[rcx-8]
sub rcx,r8
lea rax,[rcx-8]
cmp rax,1Fh
ja short 00000000000000A5h
mov rcx,r8
call 0
nop
mov rax,rsi
mov rbx,[rsp+50h]
mov rsi,[rsp+58h]
add rsp,40h
pop rdi
ret
""";

    internal const string Utf8Converter = """
mov [rsp+20h],rbx
mov [rsp+8],rcx
push rbp
push rsi
push rdi
push r14
push r15
sub rsp,30h
mov rbp,r8
mov rbx,rdx
mov rsi,rcx
xor eax,eax
mov [rsp+20h],eax
mov [rcx],rax
mov [rcx+10h],rax
mov qword ptr [rcx+18h],7
mov [rcx],ax
mov dword ptr [rsp+20h],1
lea rdi,[rdx+r8]
mov [rsp+70h],rdx
cmp rdx,rdi
je short 0000000000000076h
nop dword ptr [rax]
lea r8,[rsp+68h]
mov rdx,rdi
lea rcx,[rsp+70h]
call 0
test eax,eax
jne short 000000000000006Fh
cmp [rsp+70h],rdi
jne short 0000000000000050h
jmp short 0000000000000076h
cmp [rsp+70h],rdi
jne short 00000000000000DDh
mov rdx,rbp
mov rcx,rsi
call 0
mov [rsp+68h],rbx
cmp rbx,rdi
jae short 00000000000000DDh
mov ebp,2840h
mov r14d,3FFh
mov r15d,2400h
nop dword ptr [rax]
lea rcx,[rsp+68h]
call 0
mov ebx,eax
mov rcx,rsi
cmp eax,0FFFFh
jbe short 00000000000000CEh
mov edx,eax
shr edx,0Ah
sub dx,bp
call 0
and bx,r14w
sub bx,r15w
mov rcx,rsi
movzx edx,bx
call 0
cmp [rsp+68h],rdi
jb short 00000000000000A0h
mov rax,rsi
mov rbx,[rsp+78h]
add rsp,30h
pop r15
pop r14
pop rdi
pop rsi
pop rbp
ret
""";

    internal const string Reserve = """
mov [rsp+8],rbx
mov [rsp+10h],rbp
mov [rsp+18h],rsi
push rdi
push r14
push r15
sub rsp,20h
mov rdi,rdx
mov rbx,rcx
mov r14,[rcx+10h]
cmp r14,rdx
ja near ptr 0000000000000187h
mov rsi,[rcx+18h]
cmp rsi,rdx
je near ptr 0000000000000187h
jae near ptr 000000000000012Ah
mov rcx,rdx
sub rcx,r14
mov rbp,7FFFFFFFFFFFFFFEh
mov rax,rbp
sub rax,r14
cmp rax,rcx
jb near ptr 00000000000001B2h
mov rcx,rdx
or rcx,7
cmp rcx,rbp
ja short 00000000000000A1h
mov rdx,rsi
shr rdx,1
mov rax,rbp
sub rax,rdx
cmp rsi,rax
ja short 00000000000000A1h
lea rax,[rdx+rsi]
mov rbp,rcx
cmp rcx,rax
cmovb rbp,rax
lea rcx,[rbp+1]
mov rax,7FFFFFFFFFFFFFFFh
cmp rcx,rax
ja near ptr 00000000000001A6h
jmp short 00000000000000ABh
mov rcx,7FFFFFFFFFFFFFFFh
add rcx,rcx
call 0
mov r15,rax
mov [rbx+10h],rdi
mov [rbx+18h],rbp
lea r8,[r14*2+2]
mov rcx,rax
cmp rsi,8
jb short 0000000000000119h
mov rdi,[rbx]
mov rdx,rdi
call 0
lea rdx,[rsi*2+2]
cmp rdx,1000h
jb short 0000000000000107h
add rdx,27h
mov rcx,[rdi-8]
sub rdi,rcx
lea rax,[rdi-8]
cmp rax,1Fh
ja near ptr 00000000000001A0h
mov rdi,rcx
mov rcx,rdi
call 0
nop
mov [rbx],r15
mov [rbx+10h],r14
jmp short 0000000000000187h
mov rdx,rbx
call 0
mov [rbx],r15
mov [rbx+10h],r14
jmp short 0000000000000187h
cmp rdi,8
jae short 0000000000000187h
cmp rsi,8
jb short 0000000000000187h
mov rdi,[rcx]
lea r8,[r14*2+2]
mov rdx,rdi
call 0
mov rax,[rbx+18h]
lea rdx,[rax*2+2]
cmp rdx,1000h
jb short 0000000000000176h
add rdx,27h
mov rcx,[rdi-8]
sub rdi,rcx
lea rax,[rdi-8]
cmp rax,1Fh
ja short 00000000000001ACh
mov rdi,rcx
mov rcx,rdi
call 0
nop
mov qword ptr [rbx+18h],7
mov rbx,[rsp+40h]
mov rbp,[rsp+48h]
mov rsi,[rsp+50h]
add rsp,20h
pop r15
pop r14
pop rdi
ret
""";

    internal const string Allocate = """
push rdi
sub rsp,20h
mov edi,ecx
test ecx,ecx
jne short 0000000000000019h
mov rax,[0]
add rsp,20h
pop rdi
ret
""";

    internal const string Copy = """
mov rax,rcx
lea r10,[0]
cmp r8,0Fh
ja near ptr 0000000000000120h
nop word ptr [rax+rax]
mov r9d,[r10+r8*4]
add r9,r10
jmp r9
ret
""";

    internal const string InitializerPrefix = """
push rdi
sub rsp,20h
xor r9d,r9d
mov rdi,rcx
mov r8d,r9d
lock xadd [rcx],r8
movzx edx,r8b
not dl
test dl,1
je short 0000000000000028h
mov rax,r8
add rsp,20h
pop rdi
ret
mov ecx,r8d
mov eax,r8d
shr ecx,1
and ecx,0FFFFFFFh
shr eax,1Dh
dec eax
cmp eax,6
ja near ptr 0000000000000135h
lea r10,[0]
cdqe
mov [rsp+30h],rbx
mov edx,[r10+rax*4]
add rdx,r10
jmp rdx
""";

    internal const string StringArm = """
mov rax,[0]
lea rbx,[rcx*8]
mov r9,[rbx+rax]
test r9,r9
jne short 0000000000000096h
mov r8,[0]
mov rax,[0]
movsxd rdx,dword ptr [rax+8]
movsxd rax,dword ptr [rax+10h]
add rdx,rbx
add rax,r8
movsxd rcx,dword ptr [rdx+r8+4]
mov edx,[rdx+r8]
add rcx,rax
call 0
mov rcx,[0]
mov r9,rax
xor eax,eax
lock cmpxchg [rcx+rbx],r9
jne short 000000000000006Ah
mov rcx,[0]
add rcx,rbx
call 0
jmp short 0000000000000091h
mov rbx,[rsp+30h]
nop
mov [rdi],rax
mov r9,rax
add rsp,20h
pop rdi
ret
""";

    internal const string Publication = """
test r9,r9
je short 9
nop
mov [rdi],r9
mov rbx,[rsp+30h]
mov rax,r9
add rsp,20h
pop rdi
ret
""";

}
