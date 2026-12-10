import Mathlib

open Set
open scoped Topology Pointwise

structure FillmanLimGapRichWord (Y : Type) where
  length : ℕ+
  letter : Fin (length : ℕ) → Y

def fillmanLimPeriodicLetter {Y : Type} (x : FillmanLimGapRichWord Y) (j : ℕ) : Y :=
  x.letter ⟨j % (x.length : ℕ), Nat.mod_lt _ x.length.pos⟩

noncomputable def fillmanLimWordDistance {Y : Type} [MetricSpace Y]
    (x y : FillmanLimGapRichWord Y) : ℝ :=
  (Finset.range ((x.length : ℕ) * (y.length : ℕ))).sup'
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt (Nat.mul_pos x.length.pos y.length.pos)))
    (fun j => dist (fillmanLimPeriodicLetter x j) (fillmanLimPeriodicLetter y j))

noncomputable def fillmanLimExtend {Y : Type}
    (A : Y → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : FillmanLimGapRichWord Y) (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (List.ofFn x.letter).foldl (fun M y => A y E * M) 1

noncomputable def fillmanLimTransfer (x E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E - x, -1; 1, 0]

noncomputable def fillmanLimBlockTransfer {k : ℕ}
    (x : EuclideanSpace ℝ (Fin k)) (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (List.ofFn (fun i : Fin k => x i)).foldl (fun M a => fillmanLimTransfer a E * M) 1

def fillmanLimWordOver {Y : Type} (X : Set Y) (x : FillmanLimGapRichWord Y) : Prop :=
  ∀ i : Fin (x.length : ℕ), x.letter i ∈ X

def fillmanLimGapRichWithExceptionalSet {k : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin k))) (S : Set ℝ) : Prop :=
  IsDiscrete S ∧
    ∀ E : ℝ, E ∉ S →
      ∀ x : FillmanLimGapRichWord (EuclideanSpace ℝ (Fin k)), fillmanLimWordOver X x →
        ∀ ε : ℝ, 0 < ε →
          ∃ y : FillmanLimGapRichWord (EuclideanSpace ℝ (Fin k)),
            fillmanLimWordOver X y ∧ fillmanLimWordDistance x y < ε ∧
              2 < |Matrix.trace (fillmanLimExtend fillmanLimBlockTransfer y E)|

def fillmanLimGapRich {k : ℕ} (X : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ S : Set ℝ, fillmanLimGapRichWithExceptionalSet X S

def fillmanLimCartesianProduct {k ℓ : ℕ}
    (X₁ : Set (EuclideanSpace ℝ (Fin k))) (X₃ : Set (EuclideanSpace ℝ (Fin ℓ))) :
    Set (EuclideanSpace ℝ (Fin (k + ℓ))) :=
  {z | ∃ x : EuclideanSpace ℝ (Fin k), x ∈ X₁ ∧
    ∃ y : EuclideanSpace ℝ (Fin ℓ), y ∈ X₃ ∧
      z = WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))}

def wishpool_target_prop : Prop :=
  (∀ k : ℕ, 0 < k → ∀ X₁ X₂ : Set (EuclideanSpace ℝ (Fin k)),
    fillmanLimGapRich X₁ → fillmanLimGapRich X₂ → fillmanLimGapRich (X₁ ∪ X₂)) ∨
  (∀ k : ℕ, 0 < k → ∀ X₁ X₂ : Set (EuclideanSpace ℝ (Fin k)),
    fillmanLimGapRich X₁ → fillmanLimGapRich X₂ → fillmanLimGapRich (X₁ + X₂)) ∨
  (∀ k ℓ : ℕ, 0 < k → 0 < ℓ →
    ∀ (X₁ : Set (EuclideanSpace ℝ (Fin k))) (X₃ : Set (EuclideanSpace ℝ (Fin ℓ))),
      fillmanLimGapRich X₁ → fillmanLimGapRich X₃ →
        fillmanLimGapRich (fillmanLimCartesianProduct X₁ X₃))
