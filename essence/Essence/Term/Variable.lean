module

/-! A variable is either a declaration's name or a binding introduced by
    composition. Only diagnostics and wire formats need a spelling. -/

@[expose] public section
namespace Essence

inductive VarId where
  | named (name : String)
  | occurrence (owner : String) (v : VarId)
  | value (id : String)
  | signature (path scope : List String)
  deriving DecidableEq, Repr, Inhabited, Ord

instance : LT VarId := ltOfOrd
instance : DecidableLT VarId := fun a b => inferInstanceAs (Decidable (compare a b = .lt))

instance : Coe String VarId := ⟨VarId.named⟩

def VarId.spelling : VarId → String
  | .named n => n
  | .occurrence owner v => owner ++ "." ++ v.spelling
  | .value v => "$val." ++ v
  | .signature path scope =>
    if scope.isEmpty && !path.isEmpty && path.all (fun p => !p.isEmpty && !p.contains ':') then
      "$sym." ++ String.intercalate "::" path
    else
      let encode (xs : List String) := String.join (xs.map fun x => toString x.length ++ ":" ++ x)
      "$sym@" ++ encode scope ++ "|" ++ encode path

instance : ToString VarId := ⟨VarId.spelling⟩

end Essence
