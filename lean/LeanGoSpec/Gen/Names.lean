/-!
The project's names as the generated code and the codegen's messages spell
them, in one place so that renaming the project changes them here only. The
other places a name appears are listed in docs/reference.md ("Renaming").
-/

namespace LeanGoSpec.Gen

/-- The tool's name: the header of generated files and the prefix of errors. -/
def toolName : String := "lean-go-spec"

/-- The import path of the Go library the generated tests use. -/
def lgsPath : String := "github.com/kitagry/lean-go-spec/go/lgs"

end LeanGoSpec.Gen
