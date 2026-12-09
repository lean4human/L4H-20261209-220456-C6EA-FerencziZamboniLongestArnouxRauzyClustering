import Mathlib.Tactic

/-!
The definitions and proposition are adapted from TrureTuring at
0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5,
D5/S1/Words/ArnouxRauzyLongestClusteringRefutation.lean, lines 28–77.
Ferenczi–Zamboni, arXiv:2305.18986v1, Proposition 14 and Conjecture 1.
-/

private def FZLongestClustering.arStep (r : Fin 3) (f : Fin 3 → List (Fin 3)) : Fin 3 → List (Fin 3) :=
  Function.update (fun x => f x ++ f r) r (f r)

def FZLongestClustering.arBlocks (d : ℕ → Fin 3) (k : ℕ) (x : Fin 3) : List (Fin 3) :=
  Nat.rec (fun x => List.singleton x) (fun j f => FZLongestClustering.arStep (d j) f) k x

private noncomputable def FZLongestClustering.firstAt (d : ℕ → Fin 3) (x : Fin 3) (start : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, start ≤ k ∧ d k = x then Nat.find h else 0

def FZLongestClustering.InfOften (d : ℕ → Fin 3) : Prop := ∀ x, ∃ᶠ k in Filter.atTop, d k = x

def FZLongestClustering.Rabc (d : ℕ → Fin 3) : Prop :=
  d 0 = 0 ∧ ∃ k, d k ≠ 0 ∧ (∀ j < k, d j = 0) ∧ d k = 1

def FZLongestClustering.arLang (d : ℕ → Fin 3) : Set (List (Fin 3)) :=
  {w | ∃ k x, w <:+: FZLongestClustering.arBlocks d k x}

def FZLongestClustering.IsStandardAR (w : List (Fin 3)) : Prop :=
  ∃ d, FZLongestClustering.InfOften d ∧ ∃ k x, w = FZLongestClustering.arBlocks d k x

def FZLongestClustering.ConjugateToStandard (w : List (Fin 3)) : Prop :=
  ∃ r, FZLongestClustering.IsStandardAR (w.rotate r)

def FZLongestClustering.bwt (o : Equiv.Perm (Fin 3)) (w : List (Fin 3)) : List (Fin 3) :=
  let rs := (List.range w.length).map (fun i => w.rotate i)
  let sr := List.insertionSort (fun a b => (!(List.lex b a (fun x y => decide (o x < o y)))) = true) rs
  sr.filterMap List.getLast?

def FZLongestClustering.IsClustering (w : List (Fin 3)) : Prop :=
  ∃ o π : Equiv.Perm (Fin 3), π ≠ 1 ∧
    FZLongestClustering.bwt o w = (List.ofFn o.symm).flatMap (fun l => List.replicate (w.count (π l)) (π l))

private def FZLongestClustering.sortedStageBlocks (d : ℕ → Fin 3) (k : ℕ) : List (List (Fin 3)) :=
  (List.ofFn (FZLongestClustering.arBlocks d k)).insertionSort (fun u v => u.length ≤ v.length)

noncomputable def FZLongestClustering.propLongWord (d : ℕ → Fin 3) : List (Fin 3) :=
  let lam2 := FZLongestClustering.firstAt d 2 0
  let mua := FZLongestClustering.firstAt d 0 (lam2 + 1)
  let mub := FZLongestClustering.firstAt d 1 (lam2 + 1)
  let muy := if mua < mub then mub else mua
  let mu := Nat.findGreatest (fun j => d (j - 1) ≠ d (muy - 1)) muy
  let sb := FZLongestClustering.sortedStageBlocks d muy
  let S := sb.getD 0 []
  let M := sb.getD 1 []
  (List.replicate (muy - mu + 1) S).flatten ++ M

/-- The longest-word bound among clustering factors cyclically conjugate to a standard AR word. -/
def wishpool_target_prop : Prop :=
  ∀ d, FZLongestClustering.Rabc d → FZLongestClustering.InfOften d → ∀ w ∈ FZLongestClustering.arLang d, FZLongestClustering.IsClustering w →
    FZLongestClustering.ConjugateToStandard w → w.length ≤ (FZLongestClustering.propLongWord d).length
