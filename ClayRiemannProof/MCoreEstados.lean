/-!
# Estados de certificação M-Core

Classifica (v, c, a) = (verificação local, obrigações, autorização) em quatro estados.
São propriedades dos rótulos: nada aqui prova Riemann nem outro problema, nem fecha ponte.
`OPEN_MATH = true`. Licença: CC0 1.0 (ver `LICENSE`).
-/

namespace MCore

inductive Estado where
  | passClosed
  | passOpen
  | failClosed
  | failOpen
  deriving DecidableEq, Repr

-- Por ser uma função total, cada combinação recebe exatamente um estado.
def classificar (v c a : Bool) : Estado :=
  match a with
  | true => if v && c then .passClosed else .failOpen
  | false => if v then .passOpen else .failClosed

def politicaSegura (v c a : Bool) : Prop :=
  a = true → v = true ∧ c = true

theorem passClosed_iff (v c a : Bool) :
    classificar v c a = .passClosed ↔ v = true ∧ c = true ∧ a = true := by
  cases v <;> cases c <;> cases a <;> decide

theorem passOpen_iff (v c a : Bool) :
    classificar v c a = .passOpen ↔ v = true ∧ a = false := by
  cases v <;> cases c <;> cases a <;> decide

theorem failClosed_iff (v c a : Bool) :
    classificar v c a = .failClosed ↔ v = false ∧ a = false := by
  cases v <;> cases c <;> cases a <;> decide

theorem failOpen_iff (v c a : Bool) :
    classificar v c a = .failOpen ↔ a = true ∧ ¬ (v = true ∧ c = true) := by
  cases v <;> cases c <;> cases a <;> decide

theorem politicaSegura_iff (v c a : Bool) :
    politicaSegura v c a ↔ classificar v c a ≠ .failOpen := by
  unfold politicaSegura
  cases v <;> cases c <;> cases a <;> decide

/-- info: 'MCore.passClosed_iff' does not depend on any axioms -/
#guard_msgs in #print axioms passClosed_iff
/-- info: 'MCore.passOpen_iff' does not depend on any axioms -/
#guard_msgs in #print axioms passOpen_iff
/-- info: 'MCore.failClosed_iff' does not depend on any axioms -/
#guard_msgs in #print axioms failClosed_iff
/-- info: 'MCore.failOpen_iff' does not depend on any axioms -/
#guard_msgs in #print axioms failOpen_iff
/-- info: 'MCore.politicaSegura_iff' does not depend on any axioms -/
#guard_msgs in #print axioms politicaSegura_iff

end MCore
