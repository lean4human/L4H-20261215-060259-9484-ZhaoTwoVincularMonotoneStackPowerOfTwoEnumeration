import Mathlib

/-- On a stack already avoiding both patterns, a new occurrence must start at
the proposed top and use the old top as its adjacent second entry. The third
entry can be anywhere below. Pop and retry the same input until it can enter. -/
def zhaoTableFourPush (next : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [next])
  | top :: rest =>
      if rest.any (fun third => decide
        ((next < top ∧ top < third) ∨ (third < top ∧ top < next))) then
        let (popped, stack) := zhaoTableFourPush next rest
        (top :: popped, stack)
      else
        ([], next :: top :: rest)

/-- Process the input from left to right. The stack is written top to bottom,
so when input is exhausted it is appended directly to the output. -/
def zhaoTableFourStackSort : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | next :: input, stack =>
      let (popped, newStack) := zhaoTableFourPush next stack
      popped ++ zhaoTableFourStackSort input newStack

def zhaoTableFourContains231After (first : ℕ) : List ℕ → Bool
  | [] => false
  | second :: rest =>
      (decide (first < second) && rest.any (fun third => decide (third < first))) ||
        zhaoTableFourContains231After first rest

/-- Test for a classical 231 occurrence using all ordered triples of positions. -/
def zhaoTableFourContains231 : List ℕ → Bool
  | [] => false
  | first :: rest =>
      zhaoTableFourContains231After first rest || zhaoTableFourContains231 rest

/-- Zhao, Section 5, Table 4, last row. Both vincular patterns require adjacency
in their first two positions. The output must avoid classical 231. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      let input := (List.finRange n).map (fun i => (τ i).val)
      zhaoTableFourContains231 (zhaoTableFourStackSort input []) = false)).card = 2 ^ (n - 1)
