module
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.ByContra

abbrev TernaryAssignment (k : ℕ) := Fin k → Fin 3

def IsCover {k : ℕ} (C : Set (TernaryAssignment k)) : Prop :=
  ∀ x : TernaryAssignment k, ∃ c ∈ C, ∀ i : Fin k, c i ≠ x i

def CNFSatisfies {k : ℕ} (C : Set (TernaryAssignment k)) (x : TernaryAssignment k) : Prop :=
  ∀ c ∈ C, ∃ i : Fin k, c i = x i

theorem isCover_iff_not_exists_cnfSatisfies {k : ℕ} (C : Set (TernaryAssignment k)) :
    IsCover C ↔ ¬ ∃ x : TernaryAssignment k, CNFSatisfies C x := by
  constructor
  · intro hCover ⟨x, hSat⟩
    obtain ⟨c, hcC, hDiff⟩ := hCover x
    obtain ⟨i, hEq⟩ := hSat c hcC
    exact hDiff i hEq
  · intro hNotSat x
    apply Classical.byContradiction
    intro hNoCover
    apply hNotSat
    refine ⟨x, fun c hcC => ?_⟩
    by_contra hAllDiff
    apply hNoCover
    refine ⟨c, hcC, fun i hEq => hAllDiff ⟨i, hEq⟩⟩
