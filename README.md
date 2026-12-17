# Cpp2IL

[![NuGet](https://img.shields.io/nuget/v/Samboy063.Cpp2IL.Core)](https://www.nuget.org/packages/Samboy063.Cpp2IL.Core/)
[![Coverage Status](https://coveralls.io/repos/github/SamboyCoding/Cpp2IL/badge.svg?branch=development)](https://coveralls.io/github/SamboyCoding/Cpp2IL?branch=development)

### Need Help? Join [the discord](https://discord.gg/XdggT7XZXm)!

WIP Tool to reverse Unity's IL2CPP build process back to the original managed DLLs.

The information below almost entirely applies to the CLI application available on github releases. For documentation on
using the "core" module - which the CLI is just a wrapper around - in your own projects,
see [README_CORE.md](Cpp2IL.Core/README_CORE.md)

Uses [LibCpp2IL](LibCpp2IL) for the initial parsing and loading of metadata structures. LibCpp2IL is obtainable from the
build artifacts if you want to do something yourself with IL2CPP metadata, and is released under the MIT license. The
link above will take you to the documentation for LibCpp2IL.

## Decompiler
The decompiled CIL is pretty messy right now, the next thing is probably pattern matching to convert il2cpp specific stuff into C#
(generic ISIL should be converted into more C# specific ISIL, new object, throw, etc. instructions should be added to ISIL),
but most of the times it's at least possible to see what the method does.
Use ILSpy because it works with broken CIL better than dnSpy.

### C# recovery and recompilation

`cs-recovery` recovers method IL and exports C# projects. It checks every generated
C# source against the game's own assembly graph, including syntax and compiler
diagnostics. Build the resulting solution with .NET SDK 10:

```sh
dotnet Cpp2IL.dll --game-path /path/to/game --output-as cs-recovery --output-to recovered --low-memory-mode
dotnet build recovered/CSharp/Recovered.slnx -c Release -m:1
```

The output contains raw recovered DLLs in `Assemblies`, a separate compiler metadata
graph in `References`, and projects in `CSharp`. Projects use Unity's recovered
framework references instead of the host framework. Core system assemblies remain
binary references; application and Unity assemblies are exported as source.

`il-recovery.tsv` distinguishes recovered, partial, framework, external and failed
methods. `References/metadata-restoration.txt` records metadata changes needed to
represent CLR signatures in C#. `CSharp/source-recovery.tsv` records unrecovered
compiler diagnostics and unresolved semantic paths. Source validation preserves method bodies;
unsupported instructions and compiler errors fail recovery instead of being replaced
with warning calls, default values or throwing guards. Compiling the output does not
prove that all original behavior has been recovered. `cs-recovery` also
analyzes managed Unity methods; external native calls require the Unity runtime.
Core system framework bodies remain placeholders supplied as compiler references.

For Windows x64 empty-string leaf methods, recovery verifies the native metadata
initializer, literal cache, zero-length allocation path and complete guarded
method body. Shared slots, cache entries and guard bytes retain their identities;
`Interlocked.CompareExchange`, `Volatile.Read`/`Write` and the publication fence
remain in the generated C# instead of replacing the method with an empty return.

Integer `DIV`/`IDIV` recovery uses both halves of the native dividend and retains
the 8/16/32/64-bit quotient, remainder and register-write rules. The division
helper is embedded in Core and copied into recovered assemblies using their
own corlib; the recovered project does not depend on `Cpp2IL.Runtime`.

Loop and branch recovery assigns merged values only on the selected incoming
edge, preserves parallel copies and reads call results after the call returns.
Copy simplification keeps saved values across source reassignment and writes
through references. x86 `INC`/`DEC` retain the operand width, partial register
writes and condition flags while preserving the incoming carry flag.

x86 `MOVZX`/`MOVSX`/`MOVSXD` retain source widths, high-byte register reads and
sign extension. Bit extraction follows the actual producing partial write, so
`SETcc AL; MOVZX EAX, AL` does not read the unavailable old upper bits of RAX.
An observable register value without a known source still fails recovery.

Private stack fences can span direct calls when immutable native instructions
prove that the callee ignores the affected incoming flags. Calls remain in the
recovered body, and their return flags stay live until the caller overwrites them.
Verified non-returning calls and jump tables define frame reachability; unreachable
trap padding does not invalidate the frame, while reachable traps remain unresolved.

Native x64 integer returns project the bits consumed by the managed signature
before SSA analysis: AL for bytes and booleans, AX for words, and EAX for dwords.
Enums use their underlying integer type. This allows a proven partial-register
producer to survive without reading unrelated high bits, while preserving the
timing and faults of native memory loads. Observable unavailable register bits
remain an explicit recovery failure.
Resolved native Windows x64 calls likewise project narrow integer arguments while
SSA still records their actual bit producers. Calls keep their receivers, results
and reference writes; memory argument operands stay at their original position.
Native x64 `SHL`/`SHR`/`SAR` preserve their operand width, masked count and
partial-register writes. Logical right shifts fill with zero; arithmetic right
shifts extend the original sign bit. Zero counts keep the incoming flags, while
nonzero shifts recover their defined flags. An observed undefined flag remains
an explicit recovery failure. Memory shifts retain their original read and write.
Object allocations consume a proven metadata type token before dead-code
elimination, including matching SSA merges. Initialization checks recognize
allocation inside that type's own static constructor and keep the requirements
for every other type and base initializer. Metadata initialization calls remain
at their original position.
Inlined GC bitmap recovery follows dword copies only when the source is proven
to fit all 32 bits. It can remove a static-storage metadata read inside the GC
region only for an exact, initialized owner and only when the address has no
application use. Original managed stores, initialization calls and observable
region outputs remain subject to the existing checks. Allocation null branches
remain live because the native allocator can return null.
Unresolved Windows x64 calls retain their argument register identities through
SSA. Recovery discards a guessed general-register or SIMD argument only when immutable
native instructions prove it is never read before an independent full write or
return, including all reachable direct callees. Proven non-returning calls cut
their unreachable trap padding. Scalar partial writes, state-save instructions,
unproven inputs and an unwritten XMM0 return value stay live;
the original calls, results and memory effects remain in the recovered method.
Late signature resolution uses the complete saved register order even after
SSA replaces arguments with constants or copied locals. Mixed integer and
floating-point arguments retain their original Windows slots. If a native
non-use proof has already removed slots, the remaining application arguments
must match the resolved signature before trailing operands can be discarded.
Windows x64 stack arguments include the four home slots. The first stack
argument is at `RSP+0x28` at method entry and at `RSP+0x20` before an ordinary
call. A tail jump uses the entry layout because it pushes no new return address.
Recovery keeps those layouts distinct across saved-register frames, including
floating-point, reference and boolean arguments.
Returning native calls preserve the caller's stack position and saved-register
frame addresses. Recovery keeps RBX, RBP and R12–R15 across calls, and additionally
RSI/RDI for Windows. Volatile frame aliases end at the call.
Value-type field loads, stores and field addresses use the original local or
argument storage. This preserves by-value argument copies, writes through ref
arguments, and value-type instance receivers; struct values are not boxed or
treated as object pointers. Reference receivers retain their null faults.
Packed integer-to-float conversion can recover a scalar result when MOVD
initialized the other vector inputs to zero and the complete native leaf has
only straight-line flow and low-single uses. The conversion interprets the low
32 bits as a signed integer; observed packed lanes remain unsupported.
Scalar native field writes preserve integer and floating-point bit patterns at
the native access width, including low-dword copies from double storage.
Native 64-bit accesses spanning two adjacent 32-bit value-type fields retain
one word read or write, including floating-point bit patterns. Recovery verifies
both native field offsets and the emitted managed layout before using the
address of the first field. Gaps, overlapping fields, reference storage and
unproven layouts fail recovery instead of silently updating only one field.
Complete 128-bit copies keep all four dword fields of a proven 16-byte value
type, including copies through pointers and native struct return values.
Native vector zero idioms retain proof that all 128 bits are zero. Scalar lane
values, incomplete layouts and unproven aligned vector accesses fail recovery.

Windows x64 hidden structure returns retain the caller's buffer and the returned
address through a managed `ref` entry point. Native calls use that entry point;
the original value-returning API wraps it. Stack field accesses share one physical
buffer before SSA, preserving seeded fields, partial writes and returned aliases.
Recovery checks initialized bytes before reading stack buffers or passing them
to a callee that may read the seed. Generic signatures, virtual dispatch and
explicit interface mappings remain available during streamed assembly output.
A value-returning API with unproven complete output initialization remains partial;
the compiler cannot establish equivalence by initializing its local buffer to zero.

Source export can resume from an existing complete DLL graph without analyzing the
native game again:

```sh
dotnet Cpp2IL.dll --recovery-assemblies recovered/Assemblies --output-to recovered --low-memory-mode
```

To recover and compile every game under `windows*` in an input directory, run
`DOTNET=/path/to/dotnet ./scripts/restore-windows.sh /path/to/input /path/to/output`.
The script requires Python 3.9+ and ripgrep. It recursively discovers games beneath
`windows*` directories, records duplicate inputs using binary, metadata and player
hashes, and writes `inputs.json` plus separate recovery and compilation logs.
Every distinct input is attempted even when another fails; the final exit code
is nonzero if any input fails. Use a fresh output root to avoid stale artifacts.
Add `--discover-only` to inspect the complete input manifest without building or
recovering games. Successful compilation alone does not prove behavioral equivalence.

The entry point to decompilation is `MethodAnalysisContext.Analyze()`, it translates platform specific assembly into ISIL with `Cpp2IlInstructionSet`,
builds the control flow graph and dominator info, and the rest of the decompilation is done with `IAction` classes (`MethodAnalysisContext.analysisActions`),
these include stack analysis, simplification, applying metadata, etc. and then `Ilgenerator.GenerateIl()` translates the ISIL into CIL that's saved into managed dlls.

### Development Branch Notes

Cpp2IL has undergone a major rewrite. This branch represents work in progress, and is subject to change.

CI builds for developers can be obtained from [My Nuget Feed](https://nuget.samboy.dev/). 

The command-line interface has been simplified, going from a lot of command line options to a concept of output formats
and processing layers. However, a lot of these formats and layers are not yet implemented, so functionality is limited
compared to the previously released versions.

#### Obvious Changes:

Many options, such as `--analysis-level`, `--skip-analysis`, etc, have been removed. Analysis is now off by default and can be enabled with `--output-as dll_il_recovery`.

Equally, options like `--supress-attributes`, which previously suppressed the Cpp2ILInjected attributes, have been replaced with a process layer - this one is actually implemented,
and is called `attributeinjector`. You can enable this layer using the `--use-processor` option, and you can list other options using `--list-processors`. 

Metadata dumps and method dumps will be their own output format too, instead of both being default-on, and controlled via a dedicated option. Currently this means you'll need to run
Cpp2IL multiple times if you want both dumps, though this may change in the future if we add support for outputting to multiple formats simultaneously. Like processing layers,
output formats can be listed via the `--list-output-formats` option, and are selected via the `--output-as` option.

#### Less obvious changes:

Under the hood, the application has been almost completely rewritten. Primarily, this was necessary due to the degree Cpp2IL was dependent on the Mono.Cecil library, which had some
limitations. When we looked into switching, we realised how reliant we were on the library. This is no longer the case - the application is written around LibCpp2IL types and 
the new Analysis Context objects, and the Mono.Cecil library is no longer used, having been replaced with AsmResolver.DotNet. 

Analysis is now based on an intermediate representation called ISIL (Instruction-Set-Independent Language), which is converted into a Control Flow Graph for more intelligent analysis.

We're also working on a Plugin system which will allow third-party developers to write plugins to add support for custom instruction sets, binary formats, and eventually load 
obfuscated or encrypted metadata or binary files. 

## Command Line Options

### Basic Usage

The simplest usage of this application is for a windows x86 or x64 unity game. In that case you can just
run `Cpp2IL-Win.exe --game-path=C:\Path\To\Your\Game`
and Cpp2IL will detect your unity version, locate the files it needs, and dump the output into a cpp2il_out folder
wherever you ran the command from.

Assuming you have a single APK file (not an APKM), and are running at least cpp2il 2021.4.0, you can use the
same argument as above but pass in the path to the APK, and cpp2il will extract the files it needs from the APK.

### Supported Command Line Option Listing

|        Option         |       Argument Example        |                                                                                         Description                                                                                          |
|:---------------------:|:-----------------------------:|:--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------:|
|      --game-path      |        C:\Path\To\Game        |                                                                        Specify the path to the game folder. Required.                                                                        |
|      --exe-name       |           TestGame            |                                Specify the name of the game's exe file in case auto detection fails (because there are other exe files in the game directory)                                |
|       --verbose       |           &lt;None>           |                                                                         Log more information about what we are doing                                                                         |
|   --list-processors   |           &lt;None>           |                                                                         List available processing layers, then exit.                                                                         |
|    --use-processor    |       attributeinjector       |                                 Select a processing layer to use, which can change the raw data prior to outputting. This option can appear multiple times.                                  |
|  --processor-config   |           key=value           |                           Provide configuration options to the selected processing layers. These will be documented by the plugin which adds the processing layer.                           |
| --list-output-formats |           &lt;None>           |                                                                          List available output formats, then exit.                                                                           |
|      --output-as      |        dll_il_recovery        |                                                                          Specify the output format you wish to use.                                                                          |
|      --output-to      |          cpp2il_out           |                     Root directory to output to. This path will be passed to the selected output format, which may then create subdirectories etc. within this location.                     |
| --wasm-framework-file | C:\Path\To\webgl.framework.js | Only used in conjunction with WASM binaries. Some of these have obfuscated exports but they can be recovered via a framework.js file, which you can provide the path to using this argument. |

## Release Structure

Every single commit is built to a CI build using Github Actions - the action file can be found in the .github folder,
if you want to reproduce the builds yourself. Be aware these may not be the most stable - while there are tests to
ensure compatibility with a range of games, sometimes things do break! These are versioned by the commit they were built
from.

The release files can be downloaded from the Actions tab if you are signed into GitHub, or you can use the following links,
which always point to the latest successful CI build. Note that the .NET Framework build is provided for compatibility with 
wine/proton.

- [Windows Native Build](https://nightly.link/SamboyCoding/Cpp2IL/workflows/dotnet-core/development/Cpp2IL-net9-win-x64.zip)
- [Linux Native Build](https://nightly.link/SamboyCoding/Cpp2IL/workflows/dotnet-core/development/Cpp2IL-net9-linux-x64.zip)
- [Mac Native Build](https://nightly.link/SamboyCoding/Cpp2IL/workflows/dotnet-core/development/Cpp2IL-net9-osx-x64.zip)
- [.NET Framework 4.7.2 Windows Build](https://nightly.link/SamboyCoding/Cpp2IL/workflows/dotnet-core/development/Cpp2IL-Netframework472-Windows.zip)


On top of this, I manually release "milestone" release builds whenever I think a major set of improvements have been made. These
are NOT marked as pre-releases on github, and should (at least in theory) be stable and suitable for use on a range of
games.

## Terminal Colors and Debug Logging

From the first milestone build 2021.0, and onwards, Cpp2IL now outputs more rigidly-structured data to the console. This
includes log levels (VERB, INFO, WARN, FAIL) and associated colours (Grey for VERB, Blue for INFO, Yellow for WARN, Red
for FAIL).

As of milestone 2021.1, if Cpp2IL is able to detect that you're running in Wine/Proton, these ANSI colour codes are
disabled, as they are not supported by wine and look awful.

VERB messages will only be logged if Cpp2IL is launched with the `--verbose` option, and it would be helpful if you
could report issues with this flag enabled. For normal operation, they shouldn't be needed, unless you're curious.

If you do not wish for the output to be coloured, set the Environment Variable `NO_COLOR=true`.

## Credits

This application is built primarily using .NET 9.0, but a .NET Framework 4.7.2 build is also published for legacy purposes.

It uses the following libraries, for which I am very thankful:

(All are MIT licensed aside from XUnit which is Apache 2.0+MIT)

- [iced](https://github.com/icedland/iced) disassembler for x86
- [Capstone.NET](https://github.com/ds5678/Capstone.NET) for ARMv8 and ARMv7 disassembly, though its usage is deprecated in favor of:
- My own [Disarm](https://github.com/SamboyCoding/Disarm) library for fully-managed ARMv8/ARM64 disassembly.
- My own WasmDisassembler library for WebAssembly disassembly. This can be found in the `WasmDisassembler` subdirectory.
- [Pastel](https://github.com/silkfire/Pastel) for the console colours.
- [CommandLineParser](https://github.com/commandlineparser/commandline) so I didn't need to write one myself.
- [AsmResolver](https://github.com/Washi1337/AsmResolver) for any output formats which produce managed .NET assemblies.
- [xUnit](https://github.com/xunit/xunit) for the unit tests.
- [AssetRipper.CIL](https://github.com/AssetRipper/AssetRipper.CIL) for filling stub method bodies with IL that decompiles cleanly. 
- [AssetRipper.Primitives](https://github.com/AssetRipper/AssetRipper.Primitives) for unity version handling.

The net472 build uses the following additional libraries:
- [System.ValueTuple](https://www.nuget.org/packages/System.ValueTuple/) for value tuples in .NET Framework.
- [PolySharp](https://github.com/Sergio0694/PolySharp/) (licensed under the MIT license) for polyfilling newer runtime features in .NET Framework.

Some plugins also use additional libraries:
- The OrbisPkg plugin uses [LibOrbisPkg](https://github.com/maxton/LibOrbisPkg), which is licensed under the LGPL, version 3.
- The ControlFlowGraph plugin uses [DotNetGraph](https://github.com/vfrz/DotNetGraph), which is licensed under the MIT license, for creating dot files.
- The Pdb plugin uses [AssetRipper.Bindings.MsPdbCore](https://github.com/AssetRipper/AssetRipper.Bindings.MsPdbCore), which is licensed under the MIT license.

Cpp2IL is (very loosely, at this point) based off of [Il2CppDumper](https://github.com/Perfare/Il2CppDumper), which I forked
in 2018 and removed a lot of code, rewrote a lot, and added a lot more. But at its core, it's still got some dumper left
in it, mostly in LibCpp2IL.

It contains bits and pieces from [Il2CppInspector](https://github.com/djkaty/Il2CppInspector/), taken with permission
from djKaty, and I'd like to express my gratitude to her here for her invaluable help.

I'd like to thank the Audica Modding community and Discord for the initial inspiration for this project, lots of support
in the early days, and feature requests these days.

And finally, check out some other cool projects which link in with this one. Of course, I
mentioned [Il2CppInterop](https://github.com/BepInEx/Il2CppInterop/)
further up, but also check out [MelonLoader](https://github.com/LavaGang/MelonLoader/), which uses Cpp2IL for Dummy DLL
generation.
