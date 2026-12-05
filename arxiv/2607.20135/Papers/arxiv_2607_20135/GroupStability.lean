module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
public import Papers.arxiv_2607_20135.HilbertSchmidt

/-!
# General Group Hilbert–Schmidt Stability Rate and Stability Radius

General quantitative Hilbert–Schmidt stability framework for finitely generated groups from
`arXiv:2607.20135v1` under standard Lean axioms: multiplicative asymptotic dominance and
equivalence (`AsymptoticLe`, `AsymptoticEquiv`, `AsymptoticLeENat`, `AsymptoticEquivENat`),
coarse growth dominance and equivalence (`CoarseGrowthLe`, `CoarseGrowthEquiv`), local and global
unitary representation defects (`localDefect`, `globalDefect`), the $r$-ball stability rate
(`stabilityRate`), the Becker–Mosheiff finite-relator stability rate and generalized inverse
(`relatorDefect`, `beckerMosheiffRelRate`, `genInv`), Hilbert–Schmidt stability radius growth
(`stabilityRadius`), qualitative Hilbert–Schmidt stability (`IsHSStableGroup`), boundedness of
the stability radius and equivalence to the Becker–Mosheiff rate for finitely presented groups,
multiplicative generator independence of the stability radius, and an unconditional witness on
`Multiplicative ℤ`.

## Main declarations

- `AsymptoticLe`, `AsymptoticEquiv`, `AsymptoticLeENat`, `AsymptoticEquivENat`: multiplicative
  dominance $f(x) \le C g(C x)$ and equivalence on $(0, \infty)$ for $\mathbb{R}$-valued and
  $\mathbb{N}_\infty$-valued functions.
- `CoarseGrowthLe`, `CoarseGrowthEquiv`: coarse growth dominance $f(x) \le C g(C x) + C$ and
  equivalence for $\mathbb{N}_\infty$-valued radius growth functions on $(0, \infty)$.
- `localDefect`, `repDist`, `globalDefect`, `extendFromWordBall`: local multiplicativity defect
  on `Group.wordBall S r`, generator distance to a unitary representation, global representation
  defect on $S$, and partial-to-total extension from `Group.wordBall S r`.
- `stabilityRate`, `relatorDefect`, `beckerMosheiffRelRate`, `genInv`: $r$-stability rate,
  finite-relator defect, Becker–Mosheiff finite-relator stability rate, and generalized inverse.
- `stabilityRadius`, `IsHSStableGroup`: Hilbert–Schmidt stability radius growth (over positive
  radii $r \ge 1$) and qualitative Hilbert–Schmidt stability.
- `stabilityRadius_le_of_ker_eq_normalClosure`,
  `stabilityRate_asymptoticEquiv_genInv_beckerMosheiffRelRate`,
  `exists_stabilityRadius_le_and_beckerMosheiff_equiv_of_isFinitelyPresented`,
  `exists_stabilityRadius_le_of_isFinitelyPresented`: finite upper bound on `stabilityRadius` and
  asymptotic equivalence between `stabilityRate S r` and `genInv (beckerMosheiffRelRate S R_fin)`
  for finitely presented groups.
- `stabilityRadius_asymptoticLeENat_of_closure_eq_top`,
  `stabilityRadius_asymptoticEquivENat_of_closure_eq_top`,
  `stabilityRadius_coarseGrowthLe_of_closure_eq_top`,
  `stabilityRadius_coarseGrowthEquiv_of_closure_eq_top`: independence of `stabilityRadius` from
  the finite generating set up to `AsymptoticEquivENat` (and `CoarseGrowthEquiv`).
- `isHSStableGroup_multiplicative_int`, `exists_stabilityRadius_le_multiplicative_int`:
  unconditional non-degenerate witness for `IsHSStableGroup` and finitely presented boundedness
  on `Multiplicative ℤ`.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 2, Standing notations (`\label{subsec:notation}`, lines 266–271):
    `AsymptoticLe`, `AsymptoticEquiv`, `AsymptoticLeENat`, `AsymptoticEquivENat`,
    `CoarseGrowthLe`, `CoarseGrowthEquiv`.
  - Section 7, Definition 7.1 (`\label{def:local_global_defect}`, lines 1662–1678):
    `localDefect`, `repDist`, `globalDefect`, `extendFromWordBall`, `stabilityRate`.
  - Section 7, Definition 7.2 (`\label{def:SRad}`, lines 1684–1703):
    `stabilityRadius`, `IsHSStableGroup`, `stabilityRadius_mono`,
    `stabilityRadius_eq_one_of_lt_half`, `stabilityRadius_le_of_ker_eq_normalClosure`.
  - Section 7, Lemma 7.3 (`\label{lem:SR_fin_presented}`, lines 1722–1727):
    `relatorDefect`, `beckerMosheiffRelRate`, `genInv`,
    `stabilityRate_asymptoticEquiv_genInv_beckerMosheiffRelRate`,
    `exists_stabilityRadius_le_and_beckerMosheiff_equiv_of_isFinitelyPresented`,
    `exists_stabilityRadius_le_of_isFinitelyPresented`.
  - Section 7, Lemma 7.4 (`\label{lem:SR_independent_of_gen}`, lines 1730–1732):
    `stabilityRadius_asymptoticEquivENat_of_closure_eq_top`.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped Pointwise

/-! ### 1. Asymptotic Dominance and Coarse Growth Equivalence -/

/-- Multiplicative asymptotic dominance $f \preceq g$ on $(0, \infty)$: there exists $C \ge 1$
such that $f(x) \le C g(C x)$ for every $x > 0$. -/
def AsymptoticLe (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ C * g (C * x)

/-- Definitional unfolding of `AsymptoticLe`. -/
lemma asymptoticLe_def (f g : ℝ → ℝ) :
    AsymptoticLe f g = ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ C * g (C * x) := by rfl

/-- Characterization of `AsymptoticLe`. -/
@[simp, grind =] theorem asymptoticLe_iff {f g : ℝ → ℝ} :
    AsymptoticLe f g ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ C * g (C * x) := Iff.rfl

/-- Reflexivity of `AsymptoticLe`. -/
theorem AsymptoticLe.refl (f : ℝ → ℝ) : AsymptoticLe f f := ⟨1, le_rfl, fun _ _ ↦ by simp⟩

/-- Transitivity of `AsymptoticLe`. -/
theorem AsymptoticLe.trans {f g h : ℝ → ℝ} (hfg : AsymptoticLe f g) (hgh : AsymptoticLe g h) :
    AsymptoticLe f h := by
  rcases hfg with ⟨C₁, hC₁, h₁⟩; rcases hgh with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun x hx ↦ ?_⟩
  have hstep := h₂ (C₁ * x) (mul_pos (lt_of_lt_of_le zero_lt_one hC₁) hx)
  calc f x ≤ C₁ * g (C₁ * x) := h₁ x hx
    _ ≤ C₁ * (C₂ * h (C₂ * (C₁ * x))) := mul_le_mul_of_nonneg_left hstep (zero_le_one.trans hC₁)
    _ = C₁ * C₂ * h (C₁ * C₂ * x) := by rw [← mul_assoc C₁ C₂, ← mul_assoc C₂ C₁ x, mul_comm C₂ C₁]

/-- Multiplicative asymptotic equivalence $f \approx g$ on $(0, \infty)$. -/
def AsymptoticEquiv (f g : ℝ → ℝ) : Prop := AsymptoticLe f g ∧ AsymptoticLe g f

/-- Definitional unfolding of `AsymptoticEquiv`. -/
lemma asymptoticEquiv_def (f g : ℝ → ℝ) :
    AsymptoticEquiv f g = (AsymptoticLe f g ∧ AsymptoticLe g f) := by rfl

/-- Characterization of `AsymptoticEquiv`. -/
@[simp, grind =] theorem asymptoticEquiv_iff {f g : ℝ → ℝ} :
    AsymptoticEquiv f g ↔ AsymptoticLe f g ∧ AsymptoticLe g f := Iff.rfl

/-- Reflexivity of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.refl (f : ℝ → ℝ) : AsymptoticEquiv f f := ⟨.refl f, .refl f⟩

/-- Symmetry of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.symm {f g : ℝ → ℝ} (h : AsymptoticEquiv f g) : AsymptoticEquiv g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.trans {f g h : ℝ → ℝ} (h₁ : AsymptoticEquiv f g)
    (h₂ : AsymptoticEquiv g h) : AsymptoticEquiv f h := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Coarse growth dominance for $\mathbb{N}_\infty$-valued functions on $(0, \infty)$: there
exists $C \in \mathbb{N}$ with $C \ge 1$ such that $f(x) \le C g(C x) + C$ for every $x > 0$. -/
def CoarseGrowthLe (f g : ℝ → ℕ∞) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ (C : ℕ∞) * g ((C : ℝ) * x) + (C : ℕ∞)

/-- Definitional unfolding of `CoarseGrowthLe`. -/
lemma coarseGrowthLe_def (f g : ℝ → ℕ∞) : CoarseGrowthLe f g =
    ∃ C : ℕ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ (C : ℕ∞) * g ((C : ℝ) * x) + (C : ℕ∞) := by rfl

/-- Characterization of `CoarseGrowthLe`. -/
@[simp, grind =] theorem coarseGrowthLe_iff {f g : ℝ → ℕ∞} : CoarseGrowthLe f g ↔
    ∃ C : ℕ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → f x ≤ (C : ℕ∞) * g ((C : ℝ) * x) + (C : ℕ∞) := Iff.rfl

/-- Reflexivity of `CoarseGrowthLe`. -/
theorem CoarseGrowthLe.refl (f : ℝ → ℕ∞) : CoarseGrowthLe f f := ⟨1, le_rfl, fun _ _ ↦ by simp⟩

/-- Transitivity of `CoarseGrowthLe` when `h` is monotone on `(0, ∞)`. -/
theorem CoarseGrowthLe.trans {f g h : ℝ → ℕ∞} (hfg : CoarseGrowthLe f g)
    (hgh : CoarseGrowthLe g h) (hh : MonotoneOn h (Set.Ioi 0)) : CoarseGrowthLe f h := by
  rcases hfg with ⟨C₁, hC₁, h₁⟩; rcases hgh with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂ + C₁, by omega, fun x hx ↦ ?_⟩
  have hx₁ : 0 < (C₁ : ℝ) * x := mul_pos (Nat.cast_pos.mpr (by omega)) hx
  have hx₂ : (C₂ : ℝ) * ((C₁ : ℝ) * x) ∈ Set.Ioi (0 : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hx₁
  have hx₃ : ((C₁ * C₂ + C₁ : ℕ) : ℝ) * x ∈ Set.Ioi (0 : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hx
  have hmono : h ((C₂ : ℝ) * ((C₁ : ℝ) * x)) ≤ h (((C₁ * C₂ + C₁ : ℕ) : ℝ) * x) :=
    hh hx₂ hx₃ (by push_cast; nlinarith)
  have hC_le : ((C₁ * C₂ : ℕ) : ℕ∞) ≤ ((C₁ * C₂ + C₁ : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (Nat.le_add_right _ _)
  calc f x ≤ (C₁ : ℕ∞) * g ((C₁ : ℝ) * x) + (C₁ : ℕ∞) := h₁ x hx
    _ ≤ (C₁ : ℕ∞) * ((C₂ : ℕ∞) * h ((C₂ : ℝ) * ((C₁ : ℝ) * x)) + (C₂ : ℕ∞)) + (C₁ : ℕ∞) := by
      gcongr; exact h₂ _ hx₁
    _ = ((C₁ * C₂ : ℕ) : ℕ∞) * h ((C₂ : ℝ) * ((C₁ : ℝ) * x)) + ((C₁ * C₂ + C₁ : ℕ) : ℕ∞) := by
      rw [mul_add, ← mul_assoc, add_assoc]; norm_cast
    _ ≤ ((C₁ * C₂ + C₁ : ℕ) : ℕ∞) * h (((C₁ * C₂ + C₁ : ℕ) : ℝ) * x) +
        ((C₁ * C₂ + C₁ : ℕ) : ℕ∞) := by gcongr

/-- Coarse growth equivalence for $\mathbb{N}_\infty$-valued functions on $(0, \infty)$. -/
def CoarseGrowthEquiv (f g : ℝ → ℕ∞) : Prop := CoarseGrowthLe f g ∧ CoarseGrowthLe g f

/-- Definitional unfolding of `CoarseGrowthEquiv`. -/
lemma coarseGrowthEquiv_def (f g : ℝ → ℕ∞) :
    CoarseGrowthEquiv f g = (CoarseGrowthLe f g ∧ CoarseGrowthLe g f) := by rfl

/-- Characterization of `CoarseGrowthEquiv`. -/
@[simp, grind =] theorem coarseGrowthEquiv_iff {f g : ℝ → ℕ∞} :
    CoarseGrowthEquiv f g ↔ CoarseGrowthLe f g ∧ CoarseGrowthLe g f := Iff.rfl

/-- Reflexivity of `CoarseGrowthEquiv`. -/
theorem CoarseGrowthEquiv.refl (f : ℝ → ℕ∞) : CoarseGrowthEquiv f f := ⟨.refl f, .refl f⟩

/-- Symmetry of `CoarseGrowthEquiv`. -/
theorem CoarseGrowthEquiv.symm {f g : ℝ → ℕ∞} (h : CoarseGrowthEquiv f g) :
    CoarseGrowthEquiv g f := ⟨h.2, h.1⟩

/-- Transitivity of `CoarseGrowthEquiv` for functions monotone on `(0, ∞)`. -/
theorem CoarseGrowthEquiv.trans {f g h : ℝ → ℕ∞} (hfg : CoarseGrowthEquiv f g)
    (hgh : CoarseGrowthEquiv g h) (hf : MonotoneOn f (Set.Ioi 0))
    (hh : MonotoneOn h (Set.Ioi 0)) : CoarseGrowthEquiv f h :=
  ⟨hfg.1.trans hgh.1 hh, hgh.2.trans hfg.2 hf⟩

/-- Purely multiplicative asymptotic dominance for $\mathbb{N}_\infty$-valued functions on
$(0, \infty)$: there exists $C \in \mathbb{N}$ with $C \ge 1$ such that
$f(t) \le C g(C t)$ for every $t > 0$. -/
def AsymptoticLeENat (f g : ℝ → ℕ∞) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → f t ≤ (C : ℕ∞) * g ((C : ℝ) * t)

/-- Definitional unfolding of `AsymptoticLeENat`. -/
lemma asymptoticLeENat_def (f g : ℝ → ℕ∞) : AsymptoticLeENat f g =
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → f t ≤ (C : ℕ∞) * g ((C : ℝ) * t) := by rfl

/-- Characterization of `AsymptoticLeENat`. -/
@[simp, grind =] theorem asymptoticLeENat_iff {f g : ℝ → ℕ∞} : AsymptoticLeENat f g ↔
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → f t ≤ (C : ℕ∞) * g ((C : ℝ) * t) := Iff.rfl

/-- Reflexivity of `AsymptoticLeENat`. -/
theorem AsymptoticLeENat.refl (f : ℝ → ℕ∞) : AsymptoticLeENat f f :=
  ⟨1, le_rfl, fun _ _ ↦ by simp⟩

/-- Transitivity of `AsymptoticLeENat`. -/
theorem AsymptoticLeENat.trans {f g h : ℝ → ℕ∞} (hfg : AsymptoticLeENat f g)
    (hgh : AsymptoticLeENat g h) : AsymptoticLeENat f h := by
  rcases hfg with ⟨C₁, hC₁, h₁⟩; rcases hgh with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, Nat.mul_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  have ht₁ : 0 < (C₁ : ℝ) * t := mul_pos (Nat.cast_pos.mpr (by omega)) ht
  calc f t ≤ (C₁ : ℕ∞) * g ((C₁ : ℝ) * t) := h₁ t ht
    _ ≤ (C₁ : ℕ∞) * ((C₂ : ℕ∞) * h ((C₂ : ℝ) * ((C₁ : ℝ) * t))) := by gcongr; exact h₂ _ ht₁
    _ = ((C₁ * C₂ : ℕ) : ℕ∞) * h (((C₁ * C₂ : ℕ) : ℝ) * t) := by
      rw [← mul_assoc, ← Nat.cast_mul]; congr 2; push_cast; ring

/-- Purely multiplicative dominance implies coarse growth dominance. -/
theorem AsymptoticLeENat.coarseGrowthLe {f g : ℝ → ℕ∞} (h : AsymptoticLeENat f g) :
    CoarseGrowthLe f g := by
  rcases h with ⟨C, hC, hle⟩
  exact ⟨C, hC, fun t ht ↦ (hle t ht).trans le_self_add⟩

/-- Purely multiplicative asymptotic equivalence for $\mathbb{N}_\infty$-valued functions on
$(0, \infty)$. -/
def AsymptoticEquivENat (f g : ℝ → ℕ∞) : Prop := AsymptoticLeENat f g ∧ AsymptoticLeENat g f

/-- Definitional unfolding of `AsymptoticEquivENat`. -/
lemma asymptoticEquivENat_def (f g : ℝ → ℕ∞) :
    AsymptoticEquivENat f g = (AsymptoticLeENat f g ∧ AsymptoticLeENat g f) := by rfl

/-- Characterization of `AsymptoticEquivENat`. -/
@[simp, grind =] theorem asymptoticEquivENat_iff {f g : ℝ → ℕ∞} :
    AsymptoticEquivENat f g ↔ AsymptoticLeENat f g ∧ AsymptoticLeENat g f := Iff.rfl

/-- Reflexivity of `AsymptoticEquivENat`. -/
theorem AsymptoticEquivENat.refl (f : ℝ → ℕ∞) : AsymptoticEquivENat f f := ⟨.refl f, .refl f⟩

/-- Symmetry of `AsymptoticEquivENat`. -/
theorem AsymptoticEquivENat.symm {f g : ℝ → ℕ∞} (h : AsymptoticEquivENat f g) :
    AsymptoticEquivENat g f := ⟨h.2, h.1⟩

/-- Transitivity of `AsymptoticEquivENat`. -/
theorem AsymptoticEquivENat.trans {f g h : ℝ → ℕ∞} (hfg : AsymptoticEquivENat f g)
    (hgh : AsymptoticEquivENat g h) : AsymptoticEquivENat f h :=
  ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Purely multiplicative equivalence implies coarse growth equivalence. -/
theorem AsymptoticEquivENat.coarseGrowthEquiv {f g : ℝ → ℕ∞} (h : AsymptoticEquivENat f g) :
    CoarseGrowthEquiv f g := ⟨h.1.coarseGrowthLe, h.2.coarseGrowthLe⟩


/-! ### 2. Unitary Matrix Perturbation Helpers -/

private lemma hsNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.hsNorm (A - B) = Matrix.hsNorm (B - A) := by
  rw [← Matrix.hsNorm_neg (B - A), neg_sub]

private lemma hsNorm_unitary_sub_le_two {d : ℕ}
    (u v : unitary (Matrix (Fin d) (Fin d) ℂ)) : Matrix.hsNorm (u.1 - v.1) ≤ 2 :=
  Matrix.hsNorm_sub_le_two_of_mem_unitary u.2 v.2

private lemma hsNorm_unitary_mul_sub_mul_le {d : ℕ}
    (u u' v v' : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((u * v).1 - (u' * v').1) ≤
      Matrix.hsNorm (u.1 - u'.1) + Matrix.hsNorm (v.1 - v'.1) := by
  have hsplit : (u * v).1 - (u' * v').1 = (u.1 - u'.1) * v.1 + u'.1 * (v.1 - v'.1) := by
    change u.1 * v.1 - u'.1 * v'.1 = _; rw [sub_mul, mul_sub]; abel
  rw [hsplit]
  exact (Matrix.hsNorm_add_le _ _).trans (by
    rw [Matrix.hsNorm_mul_right_of_mem_unitary v.2, Matrix.hsNorm_mul_left_of_mem_unitary u'.2])

private lemma hsNorm_unitary_inv_sub_inv {d : ℕ}
    (u v : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((u⁻¹).1 - (v⁻¹).1) = Matrix.hsNorm (u.1 - v.1) := by
  have hu : (u⁻¹).1 * u.1 = 1 := congr_arg Subtype.val (inv_mul_cancel u)
  have hv : v.1 * (v⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel v)
  have hmul : (u⁻¹).1 - (v⁻¹).1 = -((u⁻¹).1 * (u.1 - v.1) * (v⁻¹).1) := by
    rw [mul_sub, hu, sub_mul, one_mul, mul_assoc, hv, mul_one, neg_sub]
  rw [hmul, Matrix.hsNorm_neg, Matrix.hsNorm_mul_right_of_mem_unitary v⁻¹.2,
    Matrix.hsNorm_mul_left_of_mem_unitary u⁻¹.2]

private lemma hsNorm_unitary_listProd_sub_le {α : Type*} {d : ℕ} (w : List α)
    (f g : α → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((w.map f).prod.1 - (w.map g).prod.1) ≤
      (w.map fun x ↦ Matrix.hsNorm ((f x).1 - (g x).1)).sum := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hsNorm_unitary_mul_sub_mul_le (f a) (g a) (tl.map f).prod (tl.map g).prod).trans
      (add_le_add_right ih _)

private lemma wordBall_eq_classical {G : Type*} [Group G] [inst : DecidableEq G] (S : Finset G)
    (r : ℕ) : @Group.wordBall G _ inst S r = @Group.wordBall G _ (Classical.decEq G) S r :=
  Finset.coe_injective ((@Group.coe_wordBall G _ inst S r).trans
    (@Group.coe_wordBall G _ (Classical.decEq G) S r).symm)

/-! ### 3. Local Defect, Global Defect, Stability Rate, and Stability Radius -/

/-- The triple-filtered product of `Group.wordBall S r` is nonempty, witnessed by `(1, 1)`. -/
lemma wordBallMulFilter_nonempty {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (r : ℕ) :
    ((Group.wordBall S r ×ˢ Group.wordBall S r).filter
      fun p : G × G ↦ p.1 * p.2 ∈ Group.wordBall S r).Nonempty :=
  ⟨(1, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Group.one_mem_wordBall S r, Group.one_mem_wordBall S r⟩,
    by rw [one_mul]; exact Group.one_mem_wordBall S r⟩⟩

/-- The $r$-local multiplicativity defect
$L_{S, r}(\varphi) = \max_{g, h, g h \in B_S(r)}
  \|\varphi(g h) - \varphi(g)\varphi(h)\|_{\mathrm{HS}}$
of a unitary map $\varphi : G \to U(d)$ on `Group.wordBall S r`. -/
noncomputable def localDefect {G : Type*} [Group G] {d : ℕ} (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : ℝ := by
  classical
  exact ((Group.wordBall S r ×ˢ Group.wordBall S r).filter
    fun p : G × G ↦ p.1 * p.2 ∈ Group.wordBall S r).sup'
    (wordBallMulFilter_nonempty S r)
    fun p ↦ Matrix.hsNorm ((φ (p.1 * p.2)).1 - (φ p.1).1 * (φ p.2).1)

/-- Explicit `Finset.sup'` formula for `localDefect` under any `[DecidableEq G]` instance. -/
lemma localDefect_def {G : Type*} [Group G] [DecidableEq G] {d : ℕ} (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    localDefect S r φ =
      ((Group.wordBall S r ×ˢ Group.wordBall S r).filter
        fun p : G × G ↦ p.1 * p.2 ∈ Group.wordBall S r).sup'
        (wordBallMulFilter_nonempty S r)
        fun p ↦ Matrix.hsNorm ((φ (p.1 * p.2)).1 - (φ p.1).1 * (φ p.2).1) := by
  refine Finset.sup'_congr _ ?_ fun _ _ ↦ rfl
  ext ⟨g, h⟩
  have hB := wordBall_eq_classical S r
  simp only [Finset.mem_filter, Finset.mem_product, hB]

/-- Upper-bound characterization of `localDefect` over `Group.wordBall S r`. -/
@[simp] theorem localDefect_le_iff {G : Type*} [Group G] [DecidableEq G] {d : ℕ} {S : Finset G}
    {r : ℕ} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ} :
    localDefect S r φ ≤ c ↔
      ∀ g ∈ Group.wordBall S r, ∀ h ∈ Group.wordBall S r, g * h ∈ Group.wordBall S r →
        Matrix.hsNorm ((φ (g * h)).1 - (φ g).1 * (φ h).1) ≤ c := by
  rw [localDefect_def, Finset.sup'_le_iff]
  refine ⟨fun H g hg h hh hgh ↦ H (g, h) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hgh⟩), fun H ⟨g, h⟩ hp ↦ ?_⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, hgh⟩
  rcases Finset.mem_product.mp hprod with ⟨hg, hh⟩
  exact H g hg h hh hgh

/-- Strict upper-bound characterization of `localDefect` over `Group.wordBall S r`. -/
@[simp] theorem localDefect_lt_iff {G : Type*} [Group G] [DecidableEq G] {d : ℕ} {S : Finset G}
    {r : ℕ} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ} :
    localDefect S r φ < c ↔
      ∀ g ∈ Group.wordBall S r, ∀ h ∈ Group.wordBall S r, g * h ∈ Group.wordBall S r →
        Matrix.hsNorm ((φ (g * h)).1 - (φ g).1 * (φ h).1) < c := by
  rw [localDefect_def, Finset.sup'_lt_iff]
  refine ⟨fun H g hg h hh hgh ↦ H (g, h) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hgh⟩), fun H ⟨g, h⟩ hp ↦ ?_⟩
  rcases Finset.mem_filter.mp hp with ⟨hprod, hgh⟩
  rcases Finset.mem_product.mp hprod with ⟨hg, hh⟩
  exact H g hg h hh hgh

/-- Lower-bound characterization of `localDefect` over `Group.wordBall S r`. -/
theorem le_localDefect_iff {G : Type*} [Group G] [DecidableEq G] {d : ℕ} {S : Finset G} {r : ℕ}
    {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ} :
    c ≤ localDefect S r φ ↔
      ∃ g ∈ Group.wordBall S r, ∃ h ∈ Group.wordBall S r, g * h ∈ Group.wordBall S r ∧
        c ≤ Matrix.hsNorm ((φ (g * h)).1 - (φ g).1 * (φ h).1) := by
  rw [localDefect_def, Finset.le_sup'_iff]
  constructor
  · rintro ⟨⟨g, h⟩, hp, hc⟩
    rcases Finset.mem_filter.mp hp with ⟨hprod, hgh⟩
    rcases Finset.mem_product.mp hprod with ⟨hg, hh⟩
    exact ⟨g, hg, h, hh, hgh, hc⟩
  · rintro ⟨g, hg, h, hh, hgh, hc⟩
    exact ⟨(g, h), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hgh⟩, hc⟩

/-- Pointwise bound on $\|\varphi(g h) - \varphi(g)\varphi(h)\|_{\mathrm{HS}}$ for triples in
`Group.wordBall S r`. -/
theorem hsNorm_map_mul_sub_le_localDefect {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    {S : Finset G} {r : ℕ} (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    {g h : G} (hg : g ∈ Group.wordBall S r) (hh : h ∈ Group.wordBall S r)
    (hgh : g * h ∈ Group.wordBall S r) :
    Matrix.hsNorm ((φ (g * h)).1 - (φ g).1 * (φ h).1) ≤ localDefect S r φ :=
  (localDefect_le_iff.mp le_rfl) g hg h hh hgh

/-- Nonnegativity of `localDefect`. -/
theorem localDefect_nonneg {G : Type*} [Group G] {d : ℕ} (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : 0 ≤ localDefect S r φ := by
  classical
  exact (Matrix.hsNorm_nonneg _).trans (hsNorm_map_mul_sub_le_localDefect φ
    (Group.one_mem_wordBall S r) (Group.one_mem_wordBall S r)
    (by rw [one_mul]; exact Group.one_mem_wordBall S r))

/-- Universal upper bound `localDefect S r φ ≤ 2`. -/
theorem localDefect_le_two {G : Type*} [Group G] {d : ℕ} (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : localDefect S r φ ≤ 2 := by
  classical
  exact localDefect_le_iff.mpr fun g _ h _ _ ↦ hsNorm_unitary_sub_le_two (φ (g * h)) (φ g * φ h)

/-- In dimension `d = 0`, `localDefect` vanishes identically. -/
@[simp] theorem localDefect_zero_dim {G : Type*} [Group G] (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin 0) (Fin 0) ℂ)) : localDefect S r φ = 0 := by
  refine le_antisymm ?_ (localDefect_nonneg S r φ)
  classical
  exact localDefect_le_iff.mpr fun g _ h _ _ ↦ by
    rw [Subsingleton.elim ((φ (g * h)).1 - (φ g).1 * (φ h).1) 0, Matrix.hsNorm_zero]

/-- Any genuine unitary group homomorphism has zero `localDefect`. -/
@[simp] theorem localDefect_coe_monoidHom {G : Type*} [Group G] {d : ℕ} (S : Finset G) (r : ℕ)
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : localDefect S r (fun g ↦ π g) = 0 := by
  refine le_antisymm ?_ (localDefect_nonneg S r _)
  classical
  exact localDefect_le_iff.mpr fun g _ h _ _ ↦ by
    rw [map_mul, Submonoid.coe_mul, sub_self, Matrix.hsNorm_zero]

/-- Monotonicity of `localDefect` with respect to the ball radius `r`. -/
theorem localDefect_mono {G : Type*} [Group G] {d : ℕ} (S : Finset G) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : localDefect S r₁ φ ≤ localDefect S r₂ φ := by
  classical
  exact localDefect_le_iff.mpr fun g hg h hh hgh ↦ hsNorm_map_mul_sub_le_localDefect φ
    (Group.wordBall_mono hr hg) (Group.wordBall_mono hr hh) (Group.wordBall_mono hr hgh)

/-- `localDefect S r φ` depends only on the values of `φ` on `Group.wordBall S r`. -/
theorem localDefect_congr {G : Type*} [Group G] [DecidableEq G] {d : ℕ} {S : Finset G} {r : ℕ}
    {φ₁ φ₂ : G → unitary (Matrix (Fin d) (Fin d) ℂ)}
    (h : ∀ g ∈ Group.wordBall S r, φ₁ g = φ₂ g) : localDefect S r φ₁ = localDefect S r φ₂ :=
  le_antisymm
    (localDefect_le_iff.mpr fun g hg y hy hgy ↦ by
      rw [h _ hgy, h g hg, h y hy]; exact hsNorm_map_mul_sub_le_localDefect φ₂ hg hy hgy)
    (localDefect_le_iff.mpr fun g hg y hy hgy ↦ by
      rw [← h _ hgy, ← h g hg, ← h y hy]; exact hsNorm_map_mul_sub_le_localDefect φ₁ hg hy hgy)

/-- Maximum generatorwise Hilbert–Schmidt distance
$\max_{g \in S} \|\varphi(g) - \pi(g)\|_{\mathrm{HS}}$ between $\varphi : G \to U(d)$ and a
unitary representation $\pi : G \to U(d)$ on $S$. -/
noncomputable def repDist {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun g ↦ Matrix.hsNorm ((φ g).1 - (π g).1) else 0

/-- Definitional unfolding of `repDist`. -/
lemma repDist_def {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) :
    repDist S φ π =
      if hS : S.Nonempty then S.sup' hS fun g ↦ Matrix.hsNorm ((φ g).1 - (π g).1) else 0 := by rfl

/-- Nonnegativity of `repDist`. -/
theorem repDist_nonneg {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : 0 ≤ repDist S φ π := by
  rw [repDist_def]; split_ifs with hS
  · rcases hS with ⟨g, hg⟩
    exact (Matrix.hsNorm_nonneg _).trans
      (Finset.le_sup' (f := fun x ↦ Matrix.hsNorm ((φ x).1 - (π x).1)) hg)
  · exact le_rfl

/-- Universal upper bound `repDist S φ π ≤ 2`. -/
theorem repDist_le_two {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : repDist S φ π ≤ 2 := by
  rw [repDist_def]; split_ifs with hS
  · exact Finset.sup'_le hS _ fun g _ ↦ hsNorm_unitary_sub_le_two (φ g) (π g)
  · norm_num

/-- Upper-bound characterization of `repDist` for `0 ≤ c`. -/
theorem repDist_le_iff {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)}
    {π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ} (hc : 0 ≤ c) :
    repDist S φ π ≤ c ↔ ∀ g ∈ S, Matrix.hsNorm ((φ g).1 - (π g).1) ≤ c := by
  rw [repDist_def]; split_ifs with hS
  · simp only [Finset.sup'_le_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hc]

/-- Strict upper-bound characterization of `repDist` for `0 < c`. -/
theorem repDist_lt_iff {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)}
    {π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ} (hc : 0 < c) :
    repDist S φ π < c ↔ ∀ g ∈ S, Matrix.hsNorm ((φ g).1 - (π g).1) < c := by
  rw [repDist_def]; split_ifs with hS
  · simp only [Finset.sup'_lt_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hc]

/-- Global representation defect
$G_S(\varphi) = \inf_\pi \max_{g \in S} \|\varphi(g) - \pi(g)\|_{\mathrm{HS}}$ on $S$. -/
noncomputable def globalDefect {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  ⨅ π : G →* unitary (Matrix (Fin d) (Fin d) ℂ), repDist S φ π

/-- Definitional unfolding of `globalDefect`. -/
lemma globalDefect_def {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    globalDefect S φ = ⨅ π : G →* unitary (Matrix (Fin d) (Fin d) ℂ), repDist S φ π := by rfl

private lemma bddBelow_range_repDist {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : BddBelow (Set.range (repDist S φ)) :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact repDist_nonneg S φ π⟩

/-- `globalDefect S φ` is bounded above by `repDist S φ π` for every unitary representation `π`. -/
theorem globalDefect_le_repDist {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : globalDefect S φ ≤ repDist S φ π :=
  ciInf_le (bddBelow_range_repDist S φ) π

/-- Nonnegativity of `globalDefect`. -/
theorem globalDefect_nonneg {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : 0 ≤ globalDefect S φ :=
  le_ciInf fun π ↦ repDist_nonneg S φ π

/-- Universal upper bound `globalDefect S φ ≤ 2`. -/
theorem globalDefect_le_two {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : globalDefect S φ ≤ 2 :=
  (globalDefect_le_repDist S φ 1).trans (repDist_le_two S φ 1)

/-- In dimension `d = 0`, `globalDefect` vanishes identically. -/
@[simp] theorem globalDefect_zero_dim {G : Type*} [Group G] (S : Finset G)
    (φ : G → unitary (Matrix (Fin 0) (Fin 0) ℂ)) : globalDefect S φ = 0 :=
  le_antisymm ((globalDefect_le_repDist S φ 1).trans ((repDist_le_iff le_rfl).mpr fun g _ ↦ by
    have h0 : (φ g).1 - ((1 : G →* unitary (Matrix (Fin 0) (Fin 0) ℂ)) g).1 = 0 :=
      Subsingleton.elim _ _
    rw [h0, Matrix.hsNorm_zero])) (globalDefect_nonneg S φ)

/-- Any genuine unitary group homomorphism has zero `globalDefect`. -/
@[simp] theorem globalDefect_coe_monoidHom {G : Type*} [Group G] {d : ℕ} (S : Finset G)
    (π : G →* unitary (Matrix (Fin d) (Fin d) ℂ)) : globalDefect S (fun g ↦ π g) = 0 :=
  le_antisymm ((globalDefect_le_repDist S _ π).trans
    ((repDist_le_iff le_rfl).mpr fun _ _ ↦ by simp)) (globalDefect_nonneg S _)

/-- Strict upper-bound characterization of `globalDefect` for `0 < κ`. -/
theorem globalDefect_lt_iff {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {κ : ℝ} (hκ : 0 < κ) :
    globalDefect S φ < κ ↔ ∃ π : G →* unitary (Matrix (Fin d) (Fin d) ℂ),
      ∀ g ∈ S, Matrix.hsNorm ((φ g).1 - (π g).1) < κ := by
  rw [globalDefect_def, ciInf_lt_iff (bddBelow_range_repDist S φ)]
  exact exists_congr fun _ ↦ repDist_lt_iff hκ

/-- `globalDefect S φ` depends only on the values of `φ` on `S`. -/
theorem globalDefect_congr {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    {φ₁ φ₂ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} (h : ∀ g ∈ S, φ₁ g = φ₂ g) :
    globalDefect S φ₁ = globalDefect S φ₂ := by
  have hrep : ∀ π, repDist S φ₁ π = repDist S φ₂ π := fun π ↦ by
    rw [repDist_def, repDist_def]; split_ifs with hS
    · exact Finset.sup'_congr hS rfl fun g hg ↦ by rw [h g hg]
    · rfl
  simp only [globalDefect_def, hrep]

/-- Extension of a partial unitary map on `Group.wordBall S r` to all of `G` by `1` outside. -/
noncomputable def extendFromWordBall {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    (S : Finset G) (r : ℕ) (φ₀ : Group.wordBall S r → unitary (Matrix (Fin d) (Fin d) ℂ))
    (g : G) : unitary (Matrix (Fin d) (Fin d) ℂ) :=
  if hg : g ∈ Group.wordBall S r then φ₀ ⟨g, hg⟩ else 1

/-- Definitional unfolding of `extendFromWordBall`. -/
lemma extendFromWordBall_def {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    (S : Finset G) (r : ℕ) (φ₀ : Group.wordBall S r → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    extendFromWordBall S r φ₀ =
      fun g ↦ if hg : g ∈ Group.wordBall S r then φ₀ ⟨g, hg⟩ else 1 := by rfl

/-- Evaluation of `extendFromWordBall` inside `Group.wordBall S r`. -/
@[simp, grind =] theorem extendFromWordBall_apply_of_mem {G : Type*} [Group G] [DecidableEq G]
    {d : ℕ} {S : Finset G} {r : ℕ} (φ₀ : Group.wordBall S r → unitary (Matrix (Fin d) (Fin d) ℂ))
    {g : G} (hg : g ∈ Group.wordBall S r) :
    extendFromWordBall S r φ₀ g = φ₀ ⟨g, hg⟩ := by simp [extendFromWordBall_def, hg]

/-- Restricting `φ` to `Group.wordBall S r` and extending by `1` preserves `localDefect`. -/
@[simp] theorem localDefect_extendFromWordBall_restrict {G : Type*} [Group G] [DecidableEq G]
    {d : ℕ} (S : Finset G) (r : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    localDefect S r (extendFromWordBall S r fun x ↦ φ x.1) = localDefect S r φ :=
  localDefect_congr fun _ hg ↦ extendFromWordBall_apply_of_mem _ hg

/-- For `1 ≤ r`, restricting `φ` to `Group.wordBall S r` and extending by `1` preserves
`globalDefect`. -/
@[simp] theorem globalDefect_extendFromWordBall_restrict {G : Type*} [Group G] [DecidableEq G]
    {d : ℕ} (S : Finset G) {r : ℕ} (hr : 1 ≤ r) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    globalDefect S (extendFromWordBall S r fun x ↦ φ x.1) = globalDefect S φ :=
  globalDefect_congr fun _ hg ↦ extendFromWordBall_apply_of_mem _
    (Group.wordBall_mono hr ((Group.wordBall_one S).symm ▸ Group.subset_symmUnitFinset S hg))

/-- The $r$-stability rate $\mathrm{SRate}_G^{S, r}(\kappa) \in [0, 2]$: the supremum of
$\delta \in (0, 2]$ such that every $\varphi : G \to U(d)$ with `localDefect S r φ < δ` satisfies
`globalDefect S φ < κ`. -/
noncomputable def stabilityRate {G : Type*} [Group G] (S : Finset G) (r : ℕ) (κ : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧ ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
    localDefect S r φ < δ → globalDefect S φ < κ}

/-- Definitional unfolding of `stabilityRate`. -/
lemma stabilityRate_def {G : Type*} [Group G] (S : Finset G) (r : ℕ) (κ : ℝ) :
    stabilityRate S r κ = sSup {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧
      ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
        localDefect S r φ < δ → globalDefect S φ < κ} := by rfl

private lemma bddAbove_stabilityRateSet {G : Type*} [Group G] (S : Finset G) (r : ℕ) (κ : ℝ) :
    BddAbove {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧ ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      localDefect S r φ < δ → globalDefect S φ < κ} := ⟨2, fun _ h ↦ h.2.1⟩

/-- Lower-bound introduction rule for `stabilityRate` when `0 < δ ≤ 2`. -/
theorem le_stabilityRate {G : Type*} [Group G] {S : Finset G} {r : ℕ} {κ δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 2)
    (H : ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      localDefect S r φ < δ → globalDefect S φ < κ) : δ ≤ stabilityRate S r κ :=
  le_csSup (bddAbove_stabilityRateSet S r κ) ⟨hδ₀, hδ₂, H⟩

/-- Variant of `le_stabilityRate` restricting to `[NeZero d]` when `0 < κ`. -/
theorem le_stabilityRate_of_neZero {G : Type*} [Group G] {S : Finset G} {r : ℕ} {κ δ : ℝ}
    (hκ : 0 < κ) (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 2)
    (H : ∀ (d : ℕ) [NeZero d] (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      localDefect S r φ < δ → globalDefect S φ < κ) : δ ≤ stabilityRate S r κ :=
  le_stabilityRate hδ₀ hδ₂ fun d φ hφ ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hκ
    · have : NeZero d := ⟨hd⟩; exact H d φ hφ

/-- Nonnegativity of `stabilityRate`. -/
theorem stabilityRate_nonneg {G : Type*} [Group G] (S : Finset G) (r : ℕ) (κ : ℝ) :
    0 ≤ stabilityRate S r κ := by
  rw [stabilityRate_def]; exact Real.sSup_nonneg fun _ h ↦ h.1.le

/-- Universal upper bound `stabilityRate S r κ ≤ 2`. -/
theorem stabilityRate_le_two {G : Type*} [Group G] (S : Finset G) (r : ℕ) (κ : ℝ) :
    stabilityRate S r κ ≤ 2 := by
  rw [stabilityRate_def]; exact Real.sSup_le (fun _ h ↦ h.2.1) (by norm_num)

/-- Any map with `localDefect S r φ < stabilityRate S r κ` satisfies `globalDefect S φ < κ`. -/
theorem globalDefect_lt_of_localDefect_lt_stabilityRate {G : Type*} [Group G] {d : ℕ}
    {S : Finset G} {r : ℕ} {κ : ℝ} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)}
    (hφ : localDefect S r φ < stabilityRate S r κ) : globalDefect S φ < κ := by
  have hpos : 0 < stabilityRate S r κ := (localDefect_nonneg S r φ).trans_lt hφ
  have hne : {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧ ∀ (d' : ℕ) (ψ : G → unitary (Matrix (Fin d') (Fin d') ℂ)),
      localDefect S r ψ < δ → globalDefect S ψ < κ}.Nonempty := by
    by_contra hempty
    rw [stabilityRate_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  rw [stabilityRate_def, lt_csSup_iff (bddAbove_stabilityRateSet S r κ) hne] at hφ
  rcases hφ with ⟨δ, ⟨-, -, H⟩, hlt⟩
  exact H d φ hlt

/-- Positivity characterization of `stabilityRate`. -/
theorem stabilityRate_pos_iff {G : Type*} [Group G] {S : Finset G} {r : ℕ} {κ : ℝ} :
    0 < stabilityRate S r κ ↔ ∃ δ > 0, ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      localDefect S r φ < δ → globalDefect S φ < κ :=
  ⟨fun hpos ↦ ⟨stabilityRate S r κ, hpos,
      fun _ _ hφ ↦ globalDefect_lt_of_localDefect_lt_stabilityRate hφ⟩,
    fun ⟨δ, hδ, H⟩ ↦ (lt_min hδ (by norm_num)).trans_le
      (le_stabilityRate (lt_min hδ (by norm_num)) (min_le_right _ _)
        fun d φ hφ ↦ H d φ (hφ.trans_le (min_le_left _ _)))⟩

/-- Monotonicity of `stabilityRate` in the ball radius `r`. -/
theorem stabilityRate_mono_radius {G : Type*} [Group G] (S : Finset G) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (κ : ℝ) : stabilityRate S r₁ κ ≤ stabilityRate S r₂ κ := by
  by_cases hpos : 0 < stabilityRate S r₁ κ
  · exact le_stabilityRate hpos (stabilityRate_le_two S r₁ κ) fun _ φ hφ ↦
      globalDefect_lt_of_localDefect_lt_stabilityRate ((localDefect_mono S hr φ).trans_lt hφ)
  · rw [le_antisymm (not_lt.mp hpos) (stabilityRate_nonneg S r₁ κ)]
    exact stabilityRate_nonneg S r₂ κ

/-- Monotonicity of `stabilityRate` in the target error `κ`. -/
theorem stabilityRate_mono_error {G : Type*} [Group G] (S : Finset G) (r : ℕ) {κ₁ κ₂ : ℝ}
    (hκ : κ₁ ≤ κ₂) : stabilityRate S r κ₁ ≤ stabilityRate S r κ₂ := by
  by_cases hpos : 0 < stabilityRate S r κ₁
  · exact le_stabilityRate hpos (stabilityRate_le_two S r κ₁) fun _ _ hφ ↦
      (globalDefect_lt_of_localDefect_lt_stabilityRate hφ).trans_le hκ
  · rw [le_antisymm (not_lt.mp hpos) (stabilityRate_nonneg S r κ₁)]
    exact stabilityRate_nonneg S r κ₂

/-- When `2 < κ`, `stabilityRate S r κ = 2` for every radius `r`. -/
theorem stabilityRate_eq_two_of_two_lt {G : Type*} [Group G] (S : Finset G) (r : ℕ) {κ : ℝ}
    (hκ : 2 < κ) : stabilityRate S r κ = 2 :=
  le_antisymm (stabilityRate_le_two S r κ)
    (le_stabilityRate (by norm_num) le_rfl fun _ φ _ ↦ (globalDefect_le_two S φ).trans_lt hκ)

/-- Hilbert–Schmidt stability radius growth $\mathrm{SRad}_G^S(t) \in \mathbb{N}_\infty$: the
minimal positive radius $r \ge 1$ such that `0 < stabilityRate S r (1 / t)`, or $\top$ if no
such radius exists. -/
noncomputable def stabilityRadius {G : Type*} [Group G] (S : Finset G) (t : ℝ) : ℕ∞ :=
  ⨅ r : {r : ℕ // 1 ≤ r ∧ 0 < stabilityRate S r (1 / t)}, (r.1 : ℕ∞)

/-- Definitional unfolding of `stabilityRadius`. -/
lemma stabilityRadius_def {G : Type*} [Group G] (S : Finset G) (t : ℝ) :
    stabilityRadius S t =
      ⨅ r : {r : ℕ // 1 ≤ r ∧ 0 < stabilityRate S r (1 / t)}, (r.1 : ℕ∞) := by rfl

/-- `stabilityRadius S t` is always at least `1`. -/
theorem one_le_stabilityRadius {G : Type*} [Group G] (S : Finset G) (t : ℝ) :
    (1 : ℕ∞) ≤ stabilityRadius S t := by
  rw [stabilityRadius_def]
  exact le_iInf fun r ↦ by exact_mod_cast r.2.1

/-- Exact characterization `stabilityRadius S t ≤ r ↔ 1 ≤ r ∧ 0 < stabilityRate S r (1 / t)`. -/
@[simp, grind =] theorem stabilityRadius_le_coe_iff {G : Type*} [Group G] {S : Finset G} {t : ℝ}
    {r : ℕ} : stabilityRadius S t ≤ (r : ℕ∞) ↔ 1 ≤ r ∧ 0 < stabilityRate S r (1 / t) := by
  rw [stabilityRadius_def]
  refine ⟨fun hle ↦ ?_, fun ⟨hr, hpos⟩ ↦
    iInf_le (fun x : {n : ℕ // 1 ≤ n ∧ 0 < stabilityRate S n (1 / t)} ↦ (x.1 : ℕ∞))
      ⟨r, hr, hpos⟩⟩
  have hlt := hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self r))
  rw [iInf_lt_iff] at hlt
  rcases hlt with ⟨⟨n, hn1, hn⟩, hnr⟩
  have hnr_le : n ≤ r := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnr)
  exact ⟨hn1.trans hnr_le, hn.trans_le (stabilityRate_mono_radius S hnr_le _)⟩

/-- `stabilityRadius S t = 1` if and only if `0 < stabilityRate S 1 (1 / t)`. -/
@[simp] theorem stabilityRadius_eq_one_iff {G : Type*} [Group G] {S : Finset G} {t : ℝ} :
    stabilityRadius S t = 1 ↔ 0 < stabilityRate S 1 (1 / t) :=
  ⟨fun h ↦ (stabilityRadius_le_coe_iff.mp (by simpa using h.le)).2, fun h ↦
    le_antisymm (by simpa using stabilityRadius_le_coe_iff.mpr ⟨le_rfl, h⟩)
      (one_le_stabilityRadius S t)⟩

/-- Finiteness characterization `stabilityRadius S t < ⊤` with positive radius `1 ≤ r`. -/
theorem stabilityRadius_lt_top_iff {G : Type*} [Group G] {S : Finset G} {t : ℝ} :
    stabilityRadius S t < ⊤ ↔ ∃ r : ℕ, 1 ≤ r ∧ 0 < stabilityRate S r (1 / t) := by
  rw [lt_top_iff_ne_top, Ne, stabilityRadius_def, iInf_eq_top]
  simp [ENat.natCast_ne_top]

/-- Finiteness characterization `stabilityRadius S t < ⊤` without the `1 ≤ r` constraint. -/
theorem stabilityRadius_lt_top_iff_exists {G : Type*} [Group G] {S : Finset G} {t : ℝ} :
    stabilityRadius S t < ⊤ ↔ ∃ r : ℕ, 0 < stabilityRate S r (1 / t) := by
  rw [stabilityRadius_lt_top_iff]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨max r 1, le_max_right _ _,
      hr.trans_le (stabilityRate_mono_radius S (le_max_left _ _) _)⟩⟩

/-- Divergence characterization `stabilityRadius S t = ⊤`. -/
theorem stabilityRadius_eq_top_iff {G : Type*} [Group G] {S : Finset G} {t : ℝ} :
    stabilityRadius S t = ⊤ ↔ ∀ r : ℕ, stabilityRate S r (1 / t) = 0 := by
  rw [← not_lt_top_iff, stabilityRadius_lt_top_iff_exists, not_exists]
  exact forall_congr' fun r ↦ ⟨fun h ↦ le_antisymm (not_lt.mp h) (stabilityRate_nonneg S r _),
    fun h ↦ by rw [h]; exact lt_irrefl 0⟩

/-- Monotonicity of `stabilityRadius S` on `(0, ∞)`. -/
theorem stabilityRadius_mono {G : Type*} [Group G] (S : Finset G) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (h : t₁ ≤ t₂) : stabilityRadius S t₁ ≤ stabilityRadius S t₂ := by
  rw [stabilityRadius_def, stabilityRadius_def]
  refine le_iInf fun ⟨r, hr1, hr⟩ ↦ iInf_le
    (fun x : {n : ℕ // 1 ≤ n ∧ 0 < stabilityRate S n (1 / t₁)} ↦ (x.1 : ℕ∞))
    ⟨r, hr1, hr.trans_le (stabilityRate_mono_error S r (one_div_le_one_div_of_le ht₁ h))⟩

/-- `stabilityRadius S` is `MonotoneOn` `(0, ∞)`. -/
theorem monotoneOn_stabilityRadius {G : Type*} [Group G] (S : Finset G) :
    MonotoneOn (stabilityRadius S) (Set.Ioi 0) :=
  fun _ ht₁ _ _ h ↦ stabilityRadius_mono S ht₁ h

/-- For `0 < t < 1 / 2`, `stabilityRadius S t = 1` for every group `G` and finite subset `S`. -/
theorem stabilityRadius_eq_one_of_lt_half {G : Type*} [Group G] (S : Finset G) {t : ℝ}
    (ht₀ : 0 < t) (ht : t < 1 / 2) : stabilityRadius S t = 1 := by
  rw [stabilityRadius_eq_one_iff, stabilityRate_eq_two_of_two_lt]
  · norm_num
  · rw [lt_one_div (by norm_num) ht₀]; linarith

/-- Qualitative Hilbert–Schmidt stability of a group $G$ with respect to $S$: for every $t > 0$,
`stabilityRadius S t < ⊤`. -/
def IsHSStableGroup (G : Type*) [Group G] (S : Finset G) : Prop :=
  ∀ t : ℝ, 0 < t → stabilityRadius S t < ⊤

/-- Definitional unfolding of `IsHSStableGroup`. -/
lemma isHSStableGroup_def (G : Type*) [Group G] (S : Finset G) :
    IsHSStableGroup G S = ∀ t : ℝ, 0 < t → stabilityRadius S t < ⊤ := by rfl

/-- Characterization of `IsHSStableGroup`. -/
@[simp, grind =] theorem isHSStableGroup_iff {G : Type*} [Group G] {S : Finset G} :
    IsHSStableGroup G S ↔ ∀ t : ℝ, 0 < t → stabilityRadius S t < ⊤ := Iff.rfl

/-- Characterization of `IsHSStableGroup` via positive `stabilityRate` at every `κ > 0`. -/
theorem isHSStableGroup_iff_exists_stabilityRate_pos {G : Type*} [Group G] {S : Finset G} :
    IsHSStableGroup G S ↔ ∀ κ : ℝ, 0 < κ → ∃ r : ℕ, 0 < stabilityRate S r κ :=
  ⟨fun H κ hκ ↦ by
      have ht := H (1 / κ) (one_div_pos.mpr hκ)
      rwa [stabilityRadius_lt_top_iff_exists, one_div_one_div] at ht,
    fun H t ht ↦ stabilityRadius_lt_top_iff_exists.mpr (H (1 / t) (one_div_pos.mpr ht))⟩

/-! ### 4. Becker–Mosheiff Finite-Relator Stability Rate and Generalized Inverse -/

/-- The finite-relator defect
$\max_{w \in R_{\mathrm{fin}}} \|\psi_\varphi(w) - I\|_{\mathrm{HS}}$ of a unitary map
$\varphi : G \to U(d)$ with respect to a finite relator set $R_{\mathrm{fin}} \subseteq F(S)$,
where $\psi_\varphi : F(S) \to U(d)$ is the free-group lift of $s \mapsto \varphi(s)$. -/
noncomputable def relatorDefect {G : Type*} {d : ℕ} (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  if hR : R_fin.Nonempty then
    R_fin.sup' hR fun w ↦ Matrix.hsNorm ((FreeGroup.lift (fun s : S ↦ φ s.1) w).1 - 1)
  else 0

/-- Definitional unfolding of `relatorDefect`. -/
lemma relatorDefect_def {G : Type*} {d : ℕ} (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    relatorDefect S R_fin φ =
      if hR : R_fin.Nonempty then
        R_fin.sup' hR fun w ↦ Matrix.hsNorm ((FreeGroup.lift (fun s : S ↦ φ s.1) w).1 - 1)
      else 0 := by rfl

/-- Nonnegativity of `relatorDefect`. -/
theorem relatorDefect_nonneg {G : Type*} {d : ℕ} (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    0 ≤ relatorDefect S R_fin φ := by
  rw [relatorDefect_def]; split_ifs with hR
  · rcases hR with ⟨w, hw⟩
    exact (Matrix.hsNorm_nonneg _).trans
      (Finset.le_sup' (f := fun x ↦ Matrix.hsNorm ((FreeGroup.lift (fun s : S ↦ φ s.1) x).1 - 1))
        hw)
  · exact le_rfl

/-- Upper-bound characterization of `relatorDefect` for `0 ≤ c`. -/
theorem relatorDefect_le_iff {G : Type*} {d : ℕ} {S : Finset G}
    {R_fin : Finset (FreeGroup S)} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {c : ℝ}
    (hc : 0 ≤ c) :
    relatorDefect S R_fin φ ≤ c ↔
      ∀ w ∈ R_fin, Matrix.hsNorm ((FreeGroup.lift (fun s : S ↦ φ s.1) w).1 - 1) ≤ c := by
  rw [relatorDefect_def]; split_ifs with hR
  · simp only [Finset.sup'_le_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hR, hc]

/-- Pointwise relator bound for every `w ∈ R_fin`. -/
theorem hsNorm_freeGroupLift_sub_one_le_relatorDefect {G : Type*} {d : ℕ} {S : Finset G}
    {R_fin : Finset (FreeGroup S)} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)} {w : FreeGroup S}
    (hw : w ∈ R_fin) :
    Matrix.hsNorm ((FreeGroup.lift (fun s : S ↦ φ s.1) w).1 - 1) ≤ relatorDefect S R_fin φ :=
  (relatorDefect_le_iff (relatorDefect_nonneg S R_fin φ)).mp le_rfl w hw

/-- The Becker–Mosheiff finite-relator stability rate: the supremum of `globalDefect S φ` over
all unitary maps $\varphi : G \to U(d)$ with `relatorDefect S R_fin φ < δ`. -/
noncomputable def beckerMosheiffRelRate {G : Type*} [Group G] (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (δ : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
    relatorDefect S R_fin φ < δ ∧ x = globalDefect S φ}

/-- Definitional unfolding of `beckerMosheiffRelRate`. -/
lemma beckerMosheiffRelRate_def {G : Type*} [Group G] (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (δ : ℝ) :
    beckerMosheiffRelRate S R_fin δ =
      sSup {x : ℝ | ∃ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
        relatorDefect S R_fin φ < δ ∧ x = globalDefect S φ} := by rfl

private lemma bddAbove_beckerMosheiffRelSet {G : Type*} [Group G] (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (δ : ℝ) :
    BddAbove {x : ℝ | ∃ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      relatorDefect S R_fin φ < δ ∧ x = globalDefect S φ} :=
  ⟨2, by rintro _ ⟨_, φ, -, rfl⟩; exact globalDefect_le_two S φ⟩

/-- Nonnegativity of `beckerMosheiffRelRate`. -/
theorem beckerMosheiffRelRate_nonneg {G : Type*} [Group G] (S : Finset G)
    (R_fin : Finset (FreeGroup S)) (δ : ℝ) : 0 ≤ beckerMosheiffRelRate S R_fin δ := by
  rw [beckerMosheiffRelRate_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, φ, -, rfl⟩; exact globalDefect_nonneg S φ)

/-- Pointwise domination `globalDefect S φ ≤ beckerMosheiffRelRate S R_fin δ` whenever
`relatorDefect S R_fin φ < δ`. -/
theorem globalDefect_le_beckerMosheiffRelRate {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    {R_fin : Finset (FreeGroup S)} {δ : ℝ} {φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)}
    (hφ : relatorDefect S R_fin φ < δ) :
    globalDefect S φ ≤ beckerMosheiffRelRate S R_fin δ :=
  le_csSup (bddAbove_beckerMosheiffRelSet S R_fin δ) ⟨d, φ, hφ, rfl⟩

/-- Generalized inverse $\mathrm{genInv}(f)(\kappa) = \sup\{\delta \in (0, 2] \mid f(\delta) <
\kappa\}$ on the unitary diameter interval $(0, 2]$. -/
noncomputable def genInv (f : ℝ → ℝ) (κ : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧ f δ < κ}

/-- Definitional unfolding of `genInv`. -/
lemma genInv_def (f : ℝ → ℝ) (κ : ℝ) :
    genInv f κ = sSup {δ : ℝ | 0 < δ ∧ δ ≤ 2 ∧ f δ < κ} := by rfl

/-- Nonnegativity of `genInv`. -/
theorem genInv_nonneg (f : ℝ → ℝ) (κ : ℝ) : 0 ≤ genInv f κ := by
  rw [genInv_def]; exact Real.sSup_nonneg fun _ h ↦ h.1.le

/-- Monotonicity of `genInv f` in the error threshold `κ`. -/
theorem genInv_mono (f : ℝ → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) : genInv f κ₁ ≤ genInv f κ₂ := by
  rw [genInv_def]
  exact Real.sSup_le (fun δ ⟨hδ₀, hδ₂, hlt⟩ ↦
    le_csSup ⟨2, fun _ h ↦ h.2.1⟩ ⟨hδ₀, hδ₂, hlt.trans_le hκ⟩) (genInv_nonneg f κ₂)


/-! ### 5. Word-Ball Perturbation Lemmas -/

/-- At `1 : G`, $\|\varphi(1) - 1\|_{\mathrm{HS}} \le \mathrm{localDefect}(S, r, \varphi)$. -/
theorem hsNorm_map_one_sub_one_le_localDefect {G : Type*} [Group G] {d : ℕ} (S : Finset G) (r : ℕ)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((φ 1).1 - 1) ≤ localDefect S r φ := by
  classical
  have hinv : ((φ 1)⁻¹).1 * (φ 1).1 = 1 := congr_arg Subtype.val (inv_mul_cancel (φ 1))
  have hmul : ((φ 1)⁻¹).1 * ((φ (1 * 1)).1 - (φ 1).1 * (φ 1).1) = 1 - (φ 1).1 := by
    rw [one_mul, mul_sub, ← mul_assoc, hinv, one_mul]
  rw [hsNorm_sub_comm, ← hmul, Matrix.hsNorm_mul_left_of_mem_unitary (φ 1)⁻¹.2]
  exact hsNorm_map_mul_sub_le_localDefect φ (Group.one_mem_wordBall S r)
    (Group.one_mem_wordBall S r) (by rw [one_mul]; exact Group.one_mem_wordBall S r)

/-- For `g ∈ Group.wordBall S r`, $\|\varphi(g^{-1}) - \varphi(g)^{-1}\|_{\mathrm{HS}} \le
2\,\mathrm{localDefect}(S, r, \varphi)$. -/
theorem hsNorm_map_inv_sub_inv_le_localDefect {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    {S : Finset G} {r : ℕ} (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    {g : G} (hg : g ∈ Group.wordBall S r) :
    Matrix.hsNorm ((φ g⁻¹).1 - ((φ g)⁻¹).1) ≤ 2 * localDefect S r φ := by
  have hginv : g⁻¹ ∈ Group.wordBall S r := by
    rw [Group.mem_wordBall_iff] at hg ⊢
    exact ⟨Subgroup.inv_mem _ hg.1, by rw [Group.wordLength_inv]; exact hg.2⟩
  have h1 := hsNorm_map_mul_sub_le_localDefect φ hg hginv
    (by rw [mul_inv_cancel]; exact Group.one_mem_wordBall S r)
  rw [mul_inv_cancel] at h1
  have h2 := hsNorm_map_one_sub_one_le_localDefect S r φ
  have hinv : ((φ g)⁻¹).1 * (φ g).1 = 1 := congr_arg Subtype.val (inv_mul_cancel (φ g))
  have hprod : ((φ g)⁻¹).1 * (1 - (φ g).1 * (φ g⁻¹).1) = ((φ g)⁻¹).1 - (φ g⁻¹).1 := by
    rw [mul_sub, mul_one, ← mul_assoc, hinv, one_mul]
  rw [hsNorm_sub_comm, ← hprod, Matrix.hsNorm_mul_left_of_mem_unitary (φ g)⁻¹.2]
  have hsplit : (1 : Matrix (Fin d) (Fin d) ℂ) - (φ g).1 * (φ g⁻¹).1 =
      (1 - (φ 1).1) + ((φ 1).1 - (φ g).1 * (φ g⁻¹).1) := by abel
  rw [hsplit]
  have h3 := Matrix.hsNorm_add_le (1 - (φ 1).1) ((φ 1).1 - (φ g).1 * (φ g⁻¹).1)
  rw [hsNorm_sub_comm 1 (φ 1).1] at h3
  linarith

/-- Perturbation bound along a list `w : List G` in `Group.wordBall S k` with `k * w.length ≤ R`. -/
theorem hsNorm_map_listProd_sub_le_localDefect {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    {S : Finset G} {k R : ℕ} (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) {w : List G}
    (hw : ∀ x ∈ w, x ∈ Group.wordBall S k) (hkR : k * w.length ≤ R) :
    w.prod ∈ Group.wordBall S (k * w.length) ∧
      Matrix.hsNorm ((φ w.prod).1 - (w.map φ).prod.1) ≤
        (w.length + 1 : ℝ) * localDefect S R φ := by
  induction w with
  | nil =>
    refine ⟨by simp, ?_⟩
    simpa using hsNorm_map_one_sub_one_le_localDefect S R φ
  | cons a tl ih =>
    have hlen : k * tl.length ≤ R := (Nat.mul_le_mul_left k (Nat.le_succ _)).trans hkR
    obtain ⟨htl_mem, htl_est⟩ := ih (fun x hx ↦ hw x (List.mem_cons_of_mem a hx)) hlen
    have ha_mem : a ∈ Group.wordBall S k := hw a List.mem_cons_self
    have hprod_mem : a * tl.prod ∈ Group.wordBall S (k * (tl.length + 1)) := by
      rw [Nat.mul_succ, add_comm, Group.wordBall_add]
      exact Finset.mul_mem_mul ha_mem htl_mem
    refine ⟨hprod_mem, ?_⟩
    have haR := Group.wordBall_mono ((Nat.le_mul_of_pos_right k (Nat.succ_pos _)).trans hkR) ha_mem
    have hstep := hsNorm_map_mul_sub_le_localDefect φ haR (Group.wordBall_mono hlen htl_mem)
      (Group.wordBall_mono hkR hprod_mem)
    have hsplit : (φ (a :: tl).prod).1 - ((a :: tl).map φ).prod.1 =
        ((φ (a * tl.prod)).1 - (φ a).1 * (φ tl.prod).1) +
          (φ a).1 * ((φ tl.prod).1 - (tl.map φ).prod.1) := by
      change (φ (a * tl.prod)).1 - (φ a).1 * (tl.map φ).prod.1 = _; rw [mul_sub]; abel
    rw [hsplit]
    have htri := Matrix.hsNorm_add_le ((φ (a * tl.prod)).1 - (φ a).1 * (φ tl.prod).1)
      ((φ a).1 * ((φ tl.prod).1 - (tl.map φ).prod.1))
    rw [Matrix.hsNorm_mul_left_of_mem_unitary (φ a).2] at htri
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Power perturbation bound $\|\varphi(g^n) - \varphi(g)^n\|_{\mathrm{HS}} \le
(n + 1)\,\mathrm{localDefect}(S, r, \varphi)$ for `g ∈ Group.wordBall S 1` and `n ≤ r`. -/
theorem hsNorm_map_pow_sub_pow_le_localDefect {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    {S : Finset G} {r : ℕ} (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ))
    {g : G} (hg : g ∈ Group.wordBall S 1) {n : ℕ} (hn : n ≤ r) :
    Matrix.hsNorm ((φ (g ^ n)).1 - (φ g ^ n).1) ≤ (n + 1 : ℝ) * localDefect S r φ := by
  simpa using (hsNorm_map_listProd_sub_le_localDefect (k := 1) (R := r) φ
    (w := List.replicate n g) (fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ hg) (by simp [hn])).2

/-! ### 6. Boundedness of Stability Radius for Finitely Presented Groups -/

private lemma normalClosure_hsNorm_bound {H : Type*} [Group H] (R : Finset H) {x : H}
    (hx : x ∈ Subgroup.normalClosure (R : Set H)) :
    ∃ m : ℕ, ∀ (d : ℕ) (ψ : H →* unitary (Matrix (Fin d) (Fin d) ℂ)) (B : ℝ),
      0 ≤ B → (∀ w ∈ R, Matrix.hsNorm ((ψ w).1 - 1) ≤ B) →
      Matrix.hsNorm ((ψ x).1 - 1) ≤ (m : ℝ) * B := by
  let K : Subgroup H :=
    { carrier := {y : H | ∃ m : ℕ, ∀ (d : ℕ) (ψ : H →* unitary (Matrix (Fin d) (Fin d) ℂ))
        (B : ℝ), 0 ≤ B → (∀ w ∈ R, Matrix.hsNorm ((ψ w).1 - 1) ≤ B) →
        Matrix.hsNorm ((ψ y).1 - 1) ≤ (m : ℝ) * B}
      one_mem' := ⟨0, fun _ _ _ _ _ ↦ by simp⟩
      mul_mem' := by
        rintro a b ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        refine ⟨m₁ + m₂, fun d ψ B hB hR ↦ ?_⟩
        have hsplit : (ψ (a * b)).1 - 1 = ((ψ a).1 - 1) * (ψ b).1 + ((ψ b).1 - 1) := by
          rw [map_mul, Submonoid.coe_mul, sub_mul, one_mul]; abel
        rw [hsplit, Nat.cast_add, add_mul]
        refine (Matrix.hsNorm_add_le _ _).trans ?_
        rw [Matrix.hsNorm_mul_right_of_mem_unitary (ψ b).2]
        exact add_le_add (hm₁ d ψ B hB hR) (hm₂ d ψ B hB hR)
      inv_mem' := by
        rintro a ⟨m, hm⟩
        refine ⟨m, fun d ψ B hB hR ↦ ?_⟩
        rw [map_inv]
        simpa using (hsNorm_unitary_inv_sub_inv (ψ a) 1).trans_le (hm d ψ B hB hR) }
  have hK_norm : K.Normal := ⟨by
    rintro y ⟨m, hm⟩ a
    refine ⟨m, fun d ψ B hB hR ↦ ?_⟩
    have hinv : (ψ a).1 * (ψ a⁻¹).1 = 1 :=
      congr_arg Subtype.val (show ψ a * ψ a⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    have hconj : (ψ (a * y * a⁻¹)).1 - 1 = (ψ a).1 * ((ψ y).1 - 1) * (ψ a⁻¹).1 := by
      rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, mul_sub, mul_one, sub_mul, hinv]
    rw [hconj, Matrix.hsNorm_mul_right_of_mem_unitary (ψ a⁻¹).2,
      Matrix.hsNorm_mul_left_of_mem_unitary (ψ a).2]
    exact hm d ψ B hB hR⟩
  have hRK : (R : Set H) ⊆ K := fun w hw ↦ ⟨1, fun _ _ _ _ hR ↦ by simpa using hR w hw⟩
  exact Subgroup.normalClosure_le_normal hRK hx

private lemma relatorDefect_le_mul_localDefect {G : Type*} [Group G] {d : ℕ} {S : Finset G}
    (R_fin : Finset (FreeGroup S))
    (hker : (FreeGroup.lift (Subtype.val : S → G)).ker =
      Subgroup.normalClosure (R_fin : Set (FreeGroup S)))
    {R₀ r : ℕ} (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r)
    (hlen : ∀ w ∈ R_fin, ∃ L : List (S × Bool), FreeGroup.mk L = w ∧ L.length ≤ R₀)
    (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)) :
    relatorDefect S R_fin φ ≤ (3 * (R₀ : ℝ) + 2) * localDefect S r φ := by
  classical
  let p : FreeGroup S →* G := FreeGroup.lift Subtype.val
  let ψ : FreeGroup S →* unitary (Matrix (Fin d) (Fin d) ℂ) := FreeGroup.lift fun s ↦ φ s.1
  have hB_nn : 0 ≤ (3 * (R₀ : ℝ) + 2) * localDefect S R₀ φ :=
    mul_nonneg (by positivity) (localDefect_nonneg S R₀ φ)
  have hR₀_le : relatorDefect S R_fin φ ≤ (3 * (R₀ : ℝ) + 2) * localDefect S R₀ φ := by
    rw [relatorDefect_le_iff hB_nn]
    intro w hw
    rcases hlen w hw with ⟨L, rfl, hL_len⟩
    let wG : List G := L.map fun sb ↦ cond sb.2 sb.1.1 (sb.1.1)⁻¹
    have hwG_mem : ∀ x ∈ wG, x ∈ Group.wordBall S 1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨s, b⟩, -, rfl⟩
      rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff]
      cases b <;> simp [s.2]
    have hprod_pert := (hsNorm_map_listProd_sub_le_localDefect (k := 1) (R := R₀) φ hwG_mem
      (by simpa [wG] using hL_len)).2
    have hpw : wG.prod = 1 := by
      have hker_w : FreeGroup.mk L ∈ p.ker := hker ▸ Subgroup.subset_normalClosure hw
      simpa [p, wG, FreeGroup.lift_mk] using MonoidHom.mem_ker.mp hker_w
    rw [hpw] at hprod_pert
    have htele := hsNorm_unitary_listProd_sub_le L
      (fun sb ↦ φ (cond sb.2 sb.1.1 (sb.1.1)⁻¹)) (fun sb ↦ cond sb.2 (φ sb.1.1) (φ sb.1.1)⁻¹)
    have hmap_wG : (wG.map φ).prod =
        (L.map fun sb ↦ φ (cond sb.2 sb.1.1 (sb.1.1)⁻¹)).prod := by
      simp [wG, List.map_map, Function.comp_def]
    have hψ_mk : ψ (FreeGroup.mk L) =
        (L.map fun sb ↦ cond sb.2 (φ sb.1.1) (φ sb.1.1)⁻¹).prod := FreeGroup.lift_mk
    rw [← hmap_wG, ← hψ_mk] at htele
    have hsum_le : (L.map fun sb : S × Bool ↦ Matrix.hsNorm
          ((φ (cond sb.2 sb.1.1 (sb.1.1)⁻¹)).1 - (cond sb.2 (φ sb.1.1) (φ sb.1.1)⁻¹).1)).sum ≤
        (L.length : ℝ) * (2 * localDefect S R₀ φ) := by
      refine (List.sum_le_length_nsmul _ (2 * localDefect S R₀ φ) fun val hval ↦ ?_).trans_eq
        (by simp [nsmul_eq_mul])
      rcases List.mem_map.mp hval with ⟨⟨s, b⟩, -, rfl⟩
      cases b
      · have hsR : s.1 ∈ Group.wordBall S R₀ :=
          Group.wordBall_mono hR₀ ((Group.wordBall_one S).symm ▸ Group.subset_symmUnitFinset S s.2)
        simpa using hsNorm_map_inv_sub_inv_le_localDefect φ hsR
      · simp [localDefect_nonneg S R₀ φ]
    have hone := hsNorm_map_one_sub_one_le_localDefect S R₀ φ
    have hsplit : (ψ (FreeGroup.mk L)).1 - 1 =
        ((ψ (FreeGroup.mk L)).1 - (wG.map φ).prod.1) +
          ((wG.map φ).prod.1 - (φ 1).1) + ((φ 1).1 - 1) := by abel
    change Matrix.hsNorm ((ψ (FreeGroup.mk L)).1 - 1) ≤ _
    rw [hsplit]
    have htri1 := Matrix.hsNorm_add_le
      (((ψ (FreeGroup.mk L)).1 - (wG.map φ).prod.1) + ((wG.map φ).prod.1 - (φ 1).1))
      ((φ 1).1 - 1)
    have htri2 := Matrix.hsNorm_add_le
      ((ψ (FreeGroup.mk L)).1 - (wG.map φ).prod.1) ((wG.map φ).prod.1 - (φ 1).1)
    rw [hsNorm_sub_comm (ψ (FreeGroup.mk L)).1 (wG.map φ).prod.1,
      hsNorm_sub_comm (wG.map φ).prod.1 (φ 1).1] at htri2
    have hlen_cast : (L.length : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hL_len
    have hld_nn := localDefect_nonneg S R₀ φ
    have hwG_len : wG.length = L.length := List.length_map _
    rw [hwG_len] at hprod_pert
    have hmul_le : (L.length : ℝ) * localDefect S R₀ φ ≤ (R₀ : ℝ) * localDefect S R₀ φ :=
      mul_le_mul_of_nonneg_right hlen_cast hld_nn
    linarith
  exact hR₀_le.trans (mul_le_mul_of_nonneg_left (localDefect_mono S hr φ) (by positivity))

private lemma exists_extension_localDefect_le_mul_relatorDefect {G : Type*} [Group G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (R_fin : Finset (FreeGroup S))
    (hker : (FreeGroup.lift (Subtype.val : S → G)).ker =
      Subgroup.normalClosure (R_fin : Set (FreeGroup S)))
    (r : ℕ) :
    ∃ M : ℕ, ∀ (d : ℕ) (φ : G → unitary (Matrix (Fin d) (Fin d) ℂ)),
      ∃ φ_ext : G → unitary (Matrix (Fin d) (Fin d) ℂ),
        (∀ g ∈ S, φ_ext g = φ g) ∧
        localDefect S r φ_ext ≤ (M : ℝ) * relatorDefect S R_fin φ := by
  classical
  let p : FreeGroup S →* G := FreeGroup.lift Subtype.val
  have hp_surj : Function.Surjective p :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (by simpa [Subtype.range_coe] using hS)
  let σ : G → FreeGroup S := fun g ↦
    if hg : g ∈ S then FreeGroup.of ⟨g, hg⟩ else Function.surjInv hp_surj g
  have hσ : ∀ g : G, p (σ g) = g := fun g ↦ by
    by_cases hg : g ∈ S
    · simp only [σ, dite_eq_left, hg, p, FreeGroup.lift_apply_of]
    · simp only [σ, hg, ↓reduceDIte]; exact Function.surjInv_eq hp_surj g
  have hpair_mem : ∀ q : G × G, σ (q.1 * q.2) * (σ q.1 * σ q.2)⁻¹ ∈
      Subgroup.normalClosure (R_fin : Set (FreeGroup S)) := fun q ↦ by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hσ, hσ, hσ, mul_inv_cancel]
  choose m_pair hm_pair using fun q : G × G ↦ normalClosure_hsNorm_bound R_fin (hpair_mem q)
  let M : ℕ := (Group.wordBall S r ×ˢ Group.wordBall S r).sup m_pair
  refine ⟨M, fun d φ ↦ ?_⟩
  let ψ : FreeGroup S →* unitary (Matrix (Fin d) (Fin d) ℂ) := FreeGroup.lift fun s ↦ φ s.1
  let φ_ext : G → unitary (Matrix (Fin d) (Fin d) ℂ) := fun g ↦ ψ (σ g)
  refine ⟨φ_ext, fun g hg ↦ ?_, ?_⟩
  · simp only [φ_ext, σ, dite_eq_left, hg, ψ, FreeGroup.lift_apply_of]
  · refine localDefect_le_iff.mpr fun g hg h hh _ ↦ ?_
    have hinv : (ψ (σ g * σ h)⁻¹).1 * (ψ (σ g * σ h)).1 = 1 :=
      congr_arg Subtype.val
        (show ψ (σ g * σ h)⁻¹ * ψ (σ g * σ h) = 1 by rw [← map_mul, inv_mul_cancel, map_one])
    have hsub : (φ_ext (g * h)).1 - (φ_ext g).1 * (φ_ext h).1 =
        ((ψ (σ (g * h) * (σ g * σ h)⁻¹)).1 - 1) * (ψ (σ g * σ h)).1 := by
      change (ψ (σ (g * h))).1 - (ψ (σ g)).1 * (ψ (σ h)).1 = _
      rw [sub_mul, one_mul, map_mul ψ (σ (g * h)), Submonoid.coe_mul, mul_assoc, hinv, mul_one,
        map_mul ψ (σ g), Submonoid.coe_mul]
    rw [hsub, Matrix.hsNorm_mul_right_of_mem_unitary (ψ (σ g * σ h)).2]
    have hm_le : (m_pair (g, h) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := m_pair) (Finset.mem_product.mpr ⟨hg, hh⟩))
    have hrel_nn := relatorDefect_nonneg S R_fin φ
    exact (hm_pair (g, h) d ψ (relatorDefect S R_fin φ) hrel_nn
      (fun w hw ↦ hsNorm_freeGroupLift_sub_one_le_relatorDefect hw)).trans
      (mul_le_mul_of_nonneg_right hm_le hrel_nn)

/-- If a finite set `R_fin` normally generates the kernel of `FreeGroup.lift Subtype.val :
FreeGroup S →* G` for a finite generating set `S` of a Hilbert–Schmidt stable group `G`, and
every relation in `R_fin` admits a word representation of length at most `R₀` (`1 ≤ R₀`), then
`stabilityRadius S t ≤ R₀` for all `t > 0`. -/
theorem stabilityRadius_le_of_ker_eq_normalClosure {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hstab : IsHSStableGroup G S)
    (R_fin : Finset (FreeGroup S))
    (hker : (FreeGroup.lift (Subtype.val : S → G)).ker =
      Subgroup.normalClosure (R_fin : Set (FreeGroup S)))
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀)
    (hlen : ∀ w ∈ R_fin, ∃ L : List (S × Bool), FreeGroup.mk L = w ∧ L.length ≤ R₀)
    {t : ℝ} (ht : 0 < t) : stabilityRadius S t ≤ (R₀ : ℕ∞) := by
  obtain ⟨r, -, hr_pos⟩ := stabilityRadius_lt_top_iff.mp (hstab t ht)
  obtain ⟨M, hM⟩ := exists_extension_localDefect_le_mul_relatorDefect hS R_fin hker r
  let K_const : ℝ := ((M + 1 : ℕ) : ℝ) * (3 * (R₀ : ℝ) + 2)
  have hK_pos : 0 < K_const := by positivity
  let δ := min 2 (stabilityRate S r (1 / t) / K_const)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos hK_pos)
  rw [stabilityRadius_le_coe_iff]
  refine ⟨hR₀, hδ_pos.trans_le (le_stabilityRate hδ_pos (min_le_left _ _) ?_)⟩
  intro d φ hφ_lt
  obtain ⟨φ_ext, hagree, hloc_ext⟩ := hM d φ
  have hrel := relatorDefect_le_mul_localDefect R_fin hker hR₀ le_rfl hlen φ
  have hm_lt : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self M)
  have hloc_lt : localDefect S r φ_ext < stabilityRate S r (1 / t) := by
    have hKB : (M : ℝ) * ((3 * (R₀ : ℝ) + 2) * localDefect S R₀ φ) < K_const * δ := calc
      (M : ℝ) * ((3 * (R₀ : ℝ) + 2) * localDefect S R₀ φ)
        ≤ (M : ℝ) * ((3 * (R₀ : ℝ) + 2) * δ) := by gcongr
      _ < ((M + 1 : ℕ) : ℝ) * ((3 * (R₀ : ℝ) + 2) * δ) :=
        mul_lt_mul_of_pos_right hm_lt (by positivity)
      _ = K_const * δ := by ring
    exact (hloc_ext.trans (mul_le_mul_of_nonneg_left hrel (Nat.cast_nonneg M))).trans_lt
      (hKB.trans_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq
        (mul_div_cancel₀ _ hK_pos.ne')))
  rw [globalDefect_congr fun g hg ↦ (hagree g hg).symm]
  exact globalDefect_lt_of_localDefect_lt_stabilityRate hloc_lt

/-- For a finite generating set `S` and finite relator set `R_fin` normally generating the
presentation kernel with relator word lengths at most `R₀` (`1 ≤ R₀`), the `r`-stability rate
is asymptotically equivalent for every `r ≥ R₀` to the generalized inverse of the
Becker–Mosheiff finite-relator stability rate. -/
theorem stabilityRate_asymptoticEquiv_genInv_beckerMosheiffRelRate {G : Type*} [Group G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (R_fin : Finset (FreeGroup S))
    (hker : (FreeGroup.lift (Subtype.val : S → G)).ker =
      Subgroup.normalClosure (R_fin : Set (FreeGroup S)))
    {R₀ r : ℕ} (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r)
    (hlen : ∀ w ∈ R_fin, ∃ L : List (S × Bool), FreeGroup.mk L = w ∧ L.length ≤ R₀) :
    AsymptoticEquiv (stabilityRate S r) (genInv (beckerMosheiffRelRate S R_fin)) := by
  constructor
  · obtain ⟨M_r, hM_r⟩ := exists_extension_localDefect_le_mul_relatorDefect hS R_fin hker r
    let K : ℝ := max ((M_r : ℝ) + 1) 2
    have hK_ge2 : 2 ≤ K := le_max_right _ _
    have hK_ge1 : 1 ≤ K := by linarith
    have hK_pos : 0 < K := by linarith
    have hM_lt : (M_r : ℝ) < K := (lt_add_one (M_r : ℝ)).trans_le (le_max_left _ _)
    refine ⟨K, hK_ge1, fun κ hκ ↦ ?_⟩
    rw [stabilityRate_def]
    refine Real.sSup_le (fun δ ⟨hδ₀, hδ₂, H⟩ ↦ ?_) (mul_nonneg hK_pos.le (genInv_nonneg _ _))
    let δ' : ℝ := δ / K
    have hδ'_pos : 0 < δ' := div_pos hδ₀ hK_pos
    have hδ'_le2 : δ' ≤ 2 := (div_le_self hδ₀.le hK_ge1).trans hδ₂
    have hbm_le : beckerMosheiffRelRate S R_fin δ' ≤ κ := by
      rw [beckerMosheiffRelRate_def]
      refine Real.sSup_le ?_ hκ.le
      rintro _ ⟨d, φ, hφ_rel, rfl⟩
      obtain ⟨φ_ext, hagree, hloc_ext⟩ := hM_r d φ
      have hloc_lt : localDefect S r φ_ext < δ := calc
        localDefect S r φ_ext ≤ (M_r : ℝ) * relatorDefect S R_fin φ := hloc_ext
        _ ≤ (M_r : ℝ) * δ' := mul_le_mul_of_nonneg_left hφ_rel.le (Nat.cast_nonneg _)
        _ < K * δ' := mul_lt_mul_of_pos_right hM_lt hδ'_pos
        _ = δ := mul_div_cancel₀ δ hK_pos.ne'
      rw [globalDefect_congr fun g hg ↦ (hagree g hg).symm]
      exact (H d φ_ext hloc_lt).le
    have hδ'_le : δ' ≤ genInv (beckerMosheiffRelRate S R_fin) (K * κ) :=
      le_csSup ⟨2, fun _ h ↦ h.2.1⟩ ⟨hδ'_pos, hδ'_le2, hbm_le.trans_lt (by nlinarith)⟩
    calc δ = K * δ' := (mul_div_cancel₀ δ hK_pos.ne').symm
      _ ≤ K * genInv (beckerMosheiffRelRate S R_fin) (K * κ) :=
        mul_le_mul_of_nonneg_left hδ'_le hK_pos.le
  · let C₁ : ℝ := 3 * (R₀ : ℝ) + 2
    have hC₁_ge1 : 1 ≤ C₁ := by dsimp [C₁]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
    have hC₁_pos : 0 < C₁ := by positivity
    refine ⟨C₁, hC₁_ge1, fun κ hκ ↦ ?_⟩
    rw [genInv_def]
    refine Real.sSup_le (fun δ ⟨hδ₀, hδ₂, hbm_lt⟩ ↦ ?_)
      (mul_nonneg hC₁_pos.le (stabilityRate_nonneg _ _ _))
    let δ' : ℝ := δ / C₁
    have hδ'_pos : 0 < δ' := div_pos hδ₀ hC₁_pos
    have hδ'_le2 : δ' ≤ 2 := (div_le_self hδ₀.le hC₁_ge1).trans hδ₂
    have hδ'_le : δ' ≤ stabilityRate S r κ := by
      refine le_stabilityRate hδ'_pos hδ'_le2 fun d φ hφ_loc ↦ ?_
      have hrel_lt : relatorDefect S R_fin φ < δ := calc
        relatorDefect S R_fin φ ≤ C₁ * localDefect S r φ :=
          relatorDefect_le_mul_localDefect R_fin hker hR₀ hr hlen φ
        _ < C₁ * δ' := mul_lt_mul_of_pos_left hφ_loc hC₁_pos
        _ = δ := mul_div_cancel₀ δ hC₁_pos.ne'
      exact (globalDefect_le_beckerMosheiffRelRate hrel_lt).trans_lt hbm_lt
    have hκ_le : κ ≤ C₁ * κ := le_mul_of_one_le_left hκ.le hC₁_ge1
    calc δ = C₁ * δ' := (mul_div_cancel₀ δ hC₁_pos.ne').symm
      _ ≤ C₁ * stabilityRate S r κ := mul_le_mul_of_nonneg_left hδ'_le hC₁_pos.le
      _ ≤ C₁ * stabilityRate S r (C₁ * κ) :=
        mul_le_mul_of_nonneg_left (stabilityRate_mono_error S r hκ_le) hC₁_pos.le

/-- Bundled finite-presentation stability theorem: for any finitely presented Hilbert–Schmidt
stable group `G` and finite generating set `S`, there exist a finite relator set `R_fin` normally
generating the presentation kernel and a threshold `R₀ ≥ 1` such that `stabilityRadius S t ≤ R₀`
for all `t > 0` and `stabilityRate S r` is asymptotically equivalent to
`genInv (beckerMosheiffRelRate S R_fin)` for every `r ≥ R₀`. -/
theorem exists_stabilityRadius_le_and_beckerMosheiff_equiv_of_isFinitelyPresented
    {G : Type*} [Group G] [Group.IsFinitelyPresented G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hstab : IsHSStableGroup G S) :
    ∃ (R_fin : Finset (FreeGroup S)) (R₀ : ℕ), 1 ≤ R₀ ∧
      (FreeGroup.lift (Subtype.val : S → G)).ker =
        Subgroup.normalClosure (R_fin : Set (FreeGroup S)) ∧
      (∀ t : ℝ, 0 < t → stabilityRadius S t ≤ (R₀ : ℕ∞)) ∧
      ∀ r : ℕ, R₀ ≤ r →
        AsymptoticEquiv (stabilityRate S r) (genInv (beckerMosheiffRelRate S R_fin)) := by
  classical
  let p : FreeGroup S →* G := FreeGroup.lift Subtype.val
  have hp_surj : Function.Surjective p :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (by simpa [Subtype.range_coe] using hS)
  rcases Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker p hp_surj with
    ⟨R_set, hR_fin, hR_eq⟩
  let R_fin : Finset (FreeGroup S) := hR_fin.toFinset
  have hker : p.ker = Subgroup.normalClosure (R_fin : Set (FreeGroup S)) := by
    rw [Set.Finite.coe_toFinset, hR_eq]
  have hrep : ∀ w : FreeGroup S, ∃ L : List (S × Bool), FreeGroup.mk L = w := fun w ↦ by
    obtain ⟨L, hL⟩ := Quot.exists_rep w
    exact ⟨L, FreeGroup.quot_mk_eq_mk ▸ hL⟩
  choose L_rep hL_rep using hrep
  let R₀ : ℕ := max (R_fin.sup fun w ↦ (L_rep w).length) 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  have hlen : ∀ w ∈ R_fin, ∃ L : List (S × Bool), FreeGroup.mk L = w ∧ L.length ≤ R₀ :=
    fun w hw ↦ ⟨L_rep w, hL_rep w,
      (Finset.le_sup (f := fun x : FreeGroup S ↦ (L_rep x).length) hw).trans (le_max_left _ _)⟩
  exact ⟨R_fin, R₀, hR₀, hker,
    fun t ht ↦ stabilityRadius_le_of_ker_eq_normalClosure hS hstab R_fin hker hR₀ hlen ht,
    fun r hr ↦ stabilityRate_asymptoticEquiv_genInv_beckerMosheiffRelRate hS R_fin hker hR₀ hr
      hlen⟩

/-- If a finitely presented group `G` is Hilbert–Schmidt stable with respect to a finite
generating set `S`, then `stabilityRadius S` is uniformly bounded on `(0, ∞)`. -/
theorem exists_stabilityRadius_le_of_isFinitelyPresented {G : Type*} [Group G]
    [Group.IsFinitelyPresented G] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hstab : IsHSStableGroup G S) :
    ∃ R₀ : ℕ, ∀ t : ℝ, 0 < t → stabilityRadius S t ≤ (R₀ : ℕ∞) := by
  obtain ⟨_, R₀, -, -, hrad, -⟩ :=
    exists_stabilityRadius_le_and_beckerMosheiff_equiv_of_isFinitelyPresented hS hstab
  exact ⟨R₀, hrad⟩

/-! ### 7. Multiplicative Generator Independence and `Multiplicative ℤ` Witness -/

private lemma wordBall_subset_of_subset_wordBall {G : Type*} [Group G] [DecidableEq G]
    {S₁ S₂ : Finset G} {k : ℕ} (hsub : S₁ ⊆ Group.wordBall S₂ k) (r : ℕ) :
    Group.wordBall S₁ r ⊆ Group.wordBall S₂ (k * r) := by
  have hsymm : Group.wordBall S₁ 1 ⊆ Group.wordBall S₂ k := by
    intro g hg
    rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff] at hg
    rcases hg with hg | hginv | rfl
    · exact hsub hg
    · have h1 := hsub hginv
      rw [Group.mem_wordBall_iff] at h1 ⊢
      exact ⟨(Subgroup.inv_mem_iff _).mp h1.1, by simpa [Group.wordLength_inv] using h1.2⟩
    · exact Group.one_mem_wordBall S₂ k
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Group.wordBall_add, Nat.mul_succ, Group.wordBall_add]
    exact Finset.mul_subset_mul ih hsymm

/-- Purely multiplicative asymptotic domination
`AsymptoticLeENat (stabilityRadius S₂) (stabilityRadius S₁)` between any two finite generating
sets `S₁, S₂` of `G`. -/
theorem stabilityRadius_asymptoticLeENat_of_closure_eq_top {G : Type*} [Group G]
    {S₁ S₂ : Finset G} (hS₁ : Subgroup.closure (S₁ : Set G) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    AsymptoticLeENat (stabilityRadius S₂) (stabilityRadius S₁) := by
  classical
  let k : ℕ := max (S₂.sup (fun g ↦ Group.wordLength (S₁ : Set G) g) + 1)
    (S₁.sup (fun g ↦ Group.wordLength (S₂ : Set G) g) + 1)
  have hk_pos : 1 ≤ k := le_trans (Nat.succ_pos _) (le_max_left _ _)
  have hS₂_sub : S₂ ⊆ Group.wordBall S₁ k := fun g hg ↦
    Group.mem_wordBall_iff.mpr ⟨hS₁.symm ▸ Subgroup.mem_top g,
      (Finset.le_sup (f := fun x ↦ Group.wordLength (S₁ : Set G) x) hg).trans
        ((Nat.le_succ _).trans (le_max_left _ _))⟩
  have hS₁_sub : S₁ ⊆ Group.wordBall S₂ k := fun g hg ↦
    Group.mem_wordBall_iff.mpr ⟨hS₂.symm ▸ Subgroup.mem_top g,
      (Finset.le_sup (f := fun x ↦ Group.wordLength (S₂ : Set G) x) hg).trans
        ((Nat.le_succ _).trans (le_max_right _ _))⟩
  let C : ℕ := max (2 * k) (k + k * k)
  refine ⟨C, le_trans (by omega) (le_max_left _ _), fun t ht ↦ ?_⟩
  have h2kt : 0 < (2 * k : ℝ) * t := mul_pos (by positivity) ht
  have hrad_mono : stabilityRadius S₁ ((2 * k : ℝ) * t) ≤ stabilityRadius S₁ ((C : ℝ) * t) :=
    stabilityRadius_mono S₁ h2kt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_left (2 * k) (k + k * k)) ht.le)
  rcases eq_top_or_lt_top (stabilityRadius S₁ ((2 * k : ℝ) * t)) with htop | hlt
  · have htop' : stabilityRadius S₁ ((C : ℝ) * t) = ⊤ := top_unique (htop ▸ hrad_mono)
    rw [htop', ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact le_top
  · obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have ⟨hr_one, hr_le⟩ := stabilityRadius_le_coe_iff.mp hr_eq.symm.le
    let R : ℕ := k * r + k * k
    have hR_one : 1 ≤ R := Nat.le_trans (Nat.mul_pos hk_pos hr_one) (Nat.le_add_right _ _)
    suffices hR : stabilityRadius S₂ t ≤ (R : ℕ∞) by
      have hR_le : R ≤ C * r := by
        have hkk : k * k ≤ k * k * r := Nat.le_mul_of_pos_right _ (by omega)
        have hsum : k * r + k * k ≤ (k + k * k) * r := by
          rw [Nat.add_mul]; exact Nat.add_le_add_left hkk _
        exact hsum.trans (Nat.mul_le_mul_right r (le_max_right (2 * k) (k + k * k)))
      have hr_rad : (r : ℕ∞) ≤ stabilityRadius S₁ ((C : ℝ) * t) := hr_eq ▸ hrad_mono
      refine hR.trans ?_
      calc (R : ℕ∞) ≤ ((C * r : ℕ) : ℕ∞) := Nat.cast_le.mpr hR_le
        _ = (C : ℕ∞) * (r : ℕ∞) := by norm_cast
        _ ≤ (C : ℕ∞) * stabilityRadius S₁ ((C : ℝ) * t) := by gcongr
    rw [stabilityRadius_le_coe_iff]
    refine ⟨hR_one, ?_⟩
    let δ₁ := stabilityRate S₁ r (1 / ((2 * k : ℝ) * t))
    let M : ℝ := 3 * (k : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    let δ₂ := min (min 2 δ₁) ((1 / (2 * t)) / M)
    have hδ₂_pos : 0 < δ₂ := lt_min (lt_min (by norm_num) hr_le)
      (div_pos (one_div_pos.mpr (by linarith)) hM_pos)
    refine hδ₂_pos.trans_le
      (le_stabilityRate hδ₂_pos ((min_le_left _ _).trans (min_le_left _ _)) ?_)
    intro d φ hφ
    have hloc₁ : localDefect S₁ r φ < δ₁ := by
      have hball := wordBall_subset_of_subset_wordBall hS₁_sub r
      have hle1 : localDefect S₁ r φ ≤ localDefect S₂ (k * r) φ :=
        localDefect_le_iff.mpr fun g hg y hy hgy ↦
          hsNorm_map_mul_sub_le_localDefect φ (hball hg) (hball hy) (hball hgy)
      exact (hle1.trans (localDefect_mono S₂ (Nat.le_add_right _ _) φ)).trans_lt
        (hφ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨π, hπ⟩ := (globalDefect_lt_iff (one_div_pos.mpr h2kt)).mp
      (globalDefect_lt_of_localDefect_lt_stabilityRate hloc₁)
    rw [globalDefect_lt_iff (one_div_pos.mpr ht)]
    refine ⟨π, fun s₂ hs₂ ↦ ?_⟩
    have hcl : s₂ ∈ Submonoid.closure (Group.symmUnit (S₁ : Set G)) := by
      rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure, hS₁]; trivial
    obtain ⟨w₀, hw₀, hlen₀⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hlen_le : w₀.length ≤ k := by
      rw [hlen₀, ← Group.wordLength_def]; exact (Group.mem_wordBall_iff.mp (hS₂_sub hs₂)).2
    let w : List G := w₀ ++ List.replicate (k - w₀.length) 1
    have hw_prod : w.prod = s₂ := by simp [w, List.prod_append, hw₀.2]
    have hw_len : w.length = k := by simp [w, hlen_le]
    have hw_mem : ∀ x ∈ w, x ∈ Group.symmUnitFinset S₁ := by
      intro x hx; rw [← Finset.mem_coe, Group.coe_symmUnitFinset]
      rcases List.mem_append.mp hx with hx₀ | hx₁
      · exact hw₀.1 x hx₀
      · rw [List.eq_of_mem_replicate hx₁]; exact Group.one_mem_symmUnit _
    have hw_S₂ : ∀ x ∈ w, x ∈ Group.wordBall S₂ k := fun x hx ↦ by
      have hsymm := wordBall_subset_of_subset_wordBall hS₁_sub 1
      rw [mul_one, Group.wordBall_one] at hsymm
      exact hsymm (hw_mem x hx)
    have hprod_pert := (hsNorm_map_listProd_sub_le_localDefect (k := k) (R := R) φ hw_S₂
      (by rw [hw_len]; exact Nat.le_add_left (k * k) (k * r))).2
    rw [hw_prod, hw_len] at hprod_pert
    have hletter : ∀ x ∈ w,
        Matrix.hsNorm ((φ x).1 - (π x).1) ≤ 1 / ((2 * k : ℝ) * t) + 2 * localDefect S₂ R φ := by
      intro x hx
      have hld_nn := localDefect_nonneg S₂ R φ
      have h1_pos : 0 ≤ 1 / ((2 * k : ℝ) * t) := (one_div_pos.mpr h2kt).le
      rcases Group.mem_symmUnitFinset_iff.mp (hw_mem x hx) with hxS₁ | hxinv | rfl
      · linarith [hπ x hxS₁]
      · have hxR : x⁻¹ ∈ Group.wordBall S₂ R := Group.wordBall_mono
          ((Nat.le_mul_of_pos_left k hk_pos).trans (Nat.le_add_left _ _)) (hS₁_sub hxinv)
        have hinv_pert := hsNorm_map_inv_sub_inv_le_localDefect φ hxR
        rw [inv_inv] at hinv_pert
        have hinv_rep : Matrix.hsNorm (((φ x⁻¹)⁻¹).1 - (π x).1) ≤ 1 / ((2 * k : ℝ) * t) := by
          have hπx : π x = (π x⁻¹)⁻¹ := by rw [map_inv, inv_inv]
          rw [hπx, hsNorm_unitary_inv_sub_inv]; exact (hπ x⁻¹ hxinv).le
        have hsplit : (φ x).1 - (π x).1 =
            ((φ x).1 - ((φ x⁻¹)⁻¹).1) + (((φ x⁻¹)⁻¹).1 - (π x).1) := by abel
        rw [hsplit]
        linarith [Matrix.hsNorm_add_le ((φ x).1 - ((φ x⁻¹)⁻¹).1) (((φ x⁻¹)⁻¹).1 - (π x).1)]
      · rw [map_one, OneMemClass.coe_one]
        linarith [hsNorm_map_one_sub_one_le_localDefect S₂ R φ]
    have htele := hsNorm_unitary_listProd_sub_le w φ (fun x ↦ π x)
    have hπ_prod : (w.map fun x ↦ π x).prod = π s₂ := by rw [← hw_prod, ← map_list_prod]
    rw [hπ_prod] at htele
    have hsum_le : (w.map fun x ↦ Matrix.hsNorm ((φ x).1 - (π x).1)).sum ≤
        (k : ℝ) * (1 / ((2 * k : ℝ) * t) + 2 * localDefect S₂ R φ) := by
      refine (List.sum_le_length_nsmul _ (1 / ((2 * k : ℝ) * t) + 2 * localDefect S₂ R φ)
        fun val hval ↦ ?_).trans_eq (by rw [List.length_map, hw_len, nsmul_eq_mul])
      rcases List.mem_map.mp hval with ⟨x, hx, rfl⟩
      exact hletter x hx
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel : (k : ℝ) * (1 / ((2 * k : ℝ) * t)) = 1 / (2 * t) := by field_simp
    have hsplit : (φ s₂).1 - (π s₂).1 =
        ((φ s₂).1 - (w.map φ).prod.1) + ((w.map φ).prod.1 - (π s₂).1) := by abel
    rw [hsplit]
    have htri := Matrix.hsNorm_add_le ((φ s₂).1 - (w.map φ).prod.1) ((w.map φ).prod.1 - (π s₂).1)
    have hδ₂_bound : M * δ₂ ≤ 1 / (2 * t) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne')
    have hM_lt : ((k : ℝ) + 1 + 2 * (k : ℝ)) * localDefect S₂ R φ < M * δ₂ :=
      (mul_le_mul_of_nonneg_left hφ.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right (by simp [M]; linarith) hδ₂_pos)
    have hhalf : 1 / (2 * t) + 1 / (2 * t) = 1 / t := by ring
    linarith [mul_add (k : ℝ) (1 / ((2 * k : ℝ) * t)) (2 * localDefect S₂ R φ)]

/-- For any two finite generating sets `S₁, S₂` of `G`, `stabilityRadius S₁` and
`stabilityRadius S₂` are equivalent under `AsymptoticEquivENat`. -/
theorem stabilityRadius_asymptoticEquivENat_of_closure_eq_top {G : Type*} [Group G]
    {S₁ S₂ : Finset G} (hS₁ : Subgroup.closure (S₁ : Set G) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    AsymptoticEquivENat (stabilityRadius S₁) (stabilityRadius S₂) :=
  ⟨stabilityRadius_asymptoticLeENat_of_closure_eq_top hS₂ hS₁,
    stabilityRadius_asymptoticLeENat_of_closure_eq_top hS₁ hS₂⟩

/-- Coarse growth domination `CoarseGrowthLe (stabilityRadius S₂) (stabilityRadius S₁)` between
any two finite generating sets `S₁, S₂` of `G`. -/
theorem stabilityRadius_coarseGrowthLe_of_closure_eq_top {G : Type*} [Group G]
    {S₁ S₂ : Finset G} (hS₁ : Subgroup.closure (S₁ : Set G) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    CoarseGrowthLe (stabilityRadius S₂) (stabilityRadius S₁) :=
  (stabilityRadius_asymptoticLeENat_of_closure_eq_top hS₁ hS₂).coarseGrowthLe

/-- For any two finite generating sets `S₁, S₂` of `G`, `stabilityRadius S₁` and
`stabilityRadius S₂` are equivalent under `CoarseGrowthEquiv`. -/
theorem stabilityRadius_coarseGrowthEquiv_of_closure_eq_top {G : Type*} [Group G]
    {S₁ S₂ : Finset G} (hS₁ : Subgroup.closure (S₁ : Set G) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    CoarseGrowthEquiv (stabilityRadius S₁) (stabilityRadius S₂) :=
  (stabilityRadius_asymptoticEquivENat_of_closure_eq_top hS₁ hS₂).coarseGrowthEquiv

/-- Unconditional non-degenerate witness: `Multiplicative ℤ` with standard generator `{ofAdd 1}`
is Hilbert–Schmidt stable (`stabilityRadius {ofAdd 1} t = 1` for all `t > 0`). -/
theorem isHSStableGroup_multiplicative_int :
    IsHSStableGroup (Multiplicative ℤ) {Multiplicative.ofAdd 1} := by
  rw [isHSStableGroup_iff]
  intro t ht
  have hrad : stabilityRadius ({Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ)) t = 1 := by
    rw [stabilityRadius_eq_one_iff]
    refine zero_lt_two.trans_le (le_stabilityRate zero_lt_two le_rfl fun d φ _ ↦ ?_)
    let π : Multiplicative ℤ →* unitary (Matrix (Fin d) (Fin d) ℂ) :=
      { toFun := fun x ↦ φ (Multiplicative.ofAdd 1) ^ Multiplicative.toAdd x
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [zpow_add] }
    refine (globalDefect_le_repDist _ φ π).trans_lt
      ((?h0 : repDist _ φ π ≤ 0).trans_lt (one_div_pos.mpr ht))
    refine (repDist_le_iff le_rfl).mpr fun g hg ↦ ?_
    rcases Finset.mem_singleton.mp hg with rfl
    have hπ : π (Multiplicative.ofAdd 1) = φ (Multiplicative.ofAdd 1) := by simp [π]
    rw [hπ, sub_self, Matrix.hsNorm_zero]
  rw [hrad]
  exact ENat.one_lt_top

/-- Non-vacuity witness instantiating `exists_stabilityRadius_le_of_isFinitelyPresented` on the
finitely presented Hilbert–Schmidt stable group `Multiplicative ℤ`. -/
theorem exists_stabilityRadius_le_multiplicative_int :
    ∃ R₀ : ℕ, ∀ t : ℝ, 0 < t →
      stabilityRadius ({Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ)) t ≤ (R₀ : ℕ∞) := by
  have hS : Subgroup.closure (({Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ)) :
      Set (Multiplicative ℤ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x :=
      Multiplicative.toAdd.injective (by simp)
    exact hx ▸ Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _
  exact exists_stabilityRadius_le_of_isFinitelyPresented hS isHSStableGroup_multiplicative_int

end Papers.arxiv_2607_20135
