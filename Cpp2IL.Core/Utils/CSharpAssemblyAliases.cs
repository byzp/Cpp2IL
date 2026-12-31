using System.IO;
using System.Linq;
using System.Text;
using Microsoft.CodeAnalysis;

namespace Cpp2IL.Core.Utils;

// The namespace alone cannot identify equal type names from different DLLs.
// Use a lossless identifier, shared by source spelling and compiler references.
internal static class CSharpAssemblyAliases
{
    internal static string Name(string assembly)
        => "Cpp2ILAssembly_" + string.Concat(Encoding.UTF8.GetBytes(assembly).Select(value => value.ToString("X2")));

    internal static PortableExecutableReference Reference(string path)
        => MetadataReference.CreateFromFile(path, MetadataReferenceProperties.Assembly.WithAliases(
            new[] { "global", Name(Path.GetFileNameWithoutExtension(path)) }));
}
