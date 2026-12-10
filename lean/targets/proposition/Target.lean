import Mathlib

open scoped ENat

/-- The vertex type of a creation sequence read in reverse order. -/
def MannaMandalTura.CGraphNegativeEccentricityGap.Vertices : List ℕ → Type
  | [] => PEmpty
  | a :: rest => MannaMandalTura.CGraphNegativeEccentricityGap.Vertices rest ⊕ Fin a

instance MannaMandalTura.CGraphNegativeEccentricityGap.vertexFintype :
    (rev : List ℕ) → Fintype (MannaMandalTura.CGraphNegativeEccentricityGap.Vertices rev)
  | [] => inferInstanceAs (Fintype PEmpty)
  | a :: rest => by
      change Fintype (MannaMandalTura.CGraphNegativeEccentricityGap.Vertices rest ⊕ Fin a)
      letI := MannaMandalTura.CGraphNegativeEccentricityGap.vertexFintype rest
      infer_instance

/-- Taking the complement at the first step gives the edgeless base graph. -/
def MannaMandalTura.CGraphNegativeEccentricityGap.fromReverse :
    (rev : List ℕ) → SimpleGraph (MannaMandalTura.CGraphNegativeEccentricityGap.Vertices rev)
  | [] => ⊥
  | a :: rest =>
      ((MannaMandalTura.CGraphNegativeEccentricityGap.fromReverse rest).sum
        (⊤ : SimpleGraph (Fin a)))ᶜ

/-- The C-graph of Definition 2.3, with sizes in chronological order. -/
def MannaMandalTura.CGraphNegativeEccentricityGap.graph (sizes : List ℕ) :
    SimpleGraph (MannaMandalTura.CGraphNegativeEccentricityGap.Vertices sizes.reverse) :=
  MannaMandalTura.CGraphNegativeEccentricityGap.fromReverse sizes.reverse

/-- A connected member of the class has a nonempty list of positive blocks. -/
def MannaMandalTura.CGraphNegativeEccentricityGap.valid (sizes : List ℕ) : Prop :=
  sizes ≠ [] ∧ (∀ a ∈ sizes, 0 < a) ∧
    (MannaMandalTura.CGraphNegativeEccentricityGap.graph sizes).Connected

/-- The maximum-rule eccentricity matrix from §2 of the survey. -/
noncomputable def MannaMandalTura.CGraphNegativeEccentricityGap.maxMatrix
    {V : Type} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun u v =>
    if (G.dist u v : ℕ∞) = max (G.eccent u) (G.eccent v)
    then (G.dist u v : ℝ)
    else 0

/-- The eigenvalue occurs on a finite connected C-graph of Definition 2.3. -/
def MannaMandalTura.CGraphNegativeEccentricityGap.realized (lam : ℝ) : Prop :=
  ∃ sizes : List ℕ, MannaMandalTura.CGraphNegativeEccentricityGap.valid sizes ∧
    ∃ v : MannaMandalTura.CGraphNegativeEccentricityGap.Vertices sizes.reverse → ℝ,
      v ≠ 0 ∧
        (MannaMandalTura.CGraphNegativeEccentricityGap.maxMatrix
          (MannaMandalTura.CGraphNegativeEccentricityGap.graph sizes)).mulVec v = lam • v

/-- Open Problem 14.3, C-graph interval branch. The open band is uniformly
eigenvalue-free, with witnesses against extending it at either endpoint. -/
def wishpool_target_prop : Prop :=
  let left : ℝ := -1 - Real.sqrt 2
  (∀ lam : ℝ, left < lam → lam < -2 →
    ¬ MannaMandalTura.CGraphNegativeEccentricityGap.realized lam) ∧
  (∀ ε : ℝ, 0 < ε → ∃ lam : ℝ, left - ε < lam ∧ lam ≤ left ∧
    MannaMandalTura.CGraphNegativeEccentricityGap.realized lam) ∧
  MannaMandalTura.CGraphNegativeEccentricityGap.realized (-2)
