module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.GibbsDecay
public import Papers.arxiv_2606_13234.StationaryFokkerPlanck

/-!
# Algebraic Third-Order SEBES Adjoint Taylor Expansion

Third-order Taylor polynomial operators `taylorOp3`, `taylorSStar`, `taylorEStar`, `taylorBStar`,
the composed SEBES adjoint Taylor operator `sebesTaylorStar`, its remainder `sebesRem1Star`, and
uniform $L^{1,V}$ estimates on the stationary Boltzmann density `boltzmannDensity U α` for
A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from mixture distributions*
(`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.taylorOp3`, `taylorSStar`, `taylorEStar`, `taylorBStar`,
  `sebesTaylorStar`, `sebesRem1Star`.
* `Papers.arxiv_2606_13234.sebesTaylorStar_expansion_boltzmannDensity`: algebraic third-order
  SEBES adjoint expansion on `boltzmannDensity U α` with $O(h^4)$ remainder bound in $L^{1,V}$.
* `Papers.arxiv_2606_13234.IsGibbsPolySmooth.taylorSStar`,
  `IsGibbsPolySmooth.taylorBStar`, `IsGibbsPolySmooth.taylorEStar`: preservation of
  `IsGibbsPolySmooth` under the third-order adjoint Taylor operators.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5 (lines 1251–1255, 1307–1328): algebraic SEBES adjoint expansion, $L^{1,V}$ membership
  of $\mathcal{S}^* \rho$, and $O(h^4)$ estimate for $\mathrm{R}_1^* \rho$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped BigOperators

namespace Papers.arxiv_2606_13234

section SebesTaylor

variable {d m : ℕ}
private abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Third-order Taylor polynomial operator `I + s F + (s^2 / 2) F^2 + (s^3 / 6) F^3`. -/
def taylorOp3 {X : Type*} (F : (X → ℝ) → (X → ℝ)) (s : ℝ) (g : X → ℝ) : X → ℝ :=
  fun z ↦ g z + s * F g z + (s ^ 2 / 2) * (F^[2] g) z + (s ^ 3 / 6) * (F^[3] g) z
/-- Definitional unfolding of `taylorOp3`. -/
theorem taylorOp3_def {X : Type*} (F : (X → ℝ) → (X → ℝ)) (s : ℝ) (g : X → ℝ) :
    taylorOp3 F s g = fun z ↦ g z + s * F g z + (s ^ 2 / 2) * (F^[2] g) z +
      (s ^ 3 / 6) * (F^[3] g) z := by rfl
/-- Pointwise evaluation of `taylorOp3`. -/
@[simp, grind =] theorem taylorOp3_apply {X : Type*} (F : (X → ℝ) → (X → ℝ)) (s : ℝ)
    (g : X → ℝ) (z : X) : taylorOp3 F s g z =
      g z + s * F g z + (s ^ 2 / 2) * (F^[2] g) z + (s ^ 3 / 6) * (F^[3] g) z := by rfl
/-- Third-order Taylor operator for the switching adjoint generator `opSStar Q`. -/
def taylorSStar (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (g : RegimeState d m → ℝ) : RegimeState d m → ℝ := taylorOp3 (opSStar Q) s g
/-- Definitional unfolding of `taylorSStar`. -/
theorem taylorSStar_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (g : RegimeState d m → ℝ) : taylorSStar Q s g = taylorOp3 (opSStar Q) s g := by rfl
/-- Pointwise evaluation of `taylorSStar`. -/
@[simp, grind =] theorem taylorSStar_apply
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : taylorSStar Q s g z = taylorOp3 (opSStar Q) s g z := by rfl
/-- Third-order Taylor operator for the velocity-refreshment/drift adjoint `opEStar φ lam`. -/
def taylorEStar (φ lam s : ℝ) (g : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  taylorOp3 (opEStar φ lam) s g
/-- Definitional unfolding of `taylorEStar`. -/
theorem taylorEStar_def (φ lam s : ℝ) (g : RegimeState d m → ℝ) :
    taylorEStar φ lam s g = taylorOp3 (opEStar φ lam) s g := by rfl
/-- Pointwise evaluation of `taylorEStar`. -/
@[simp, grind =] theorem taylorEStar_apply (φ lam s : ℝ) (g : RegimeState d m → ℝ)
    (z : RegimeState d m) : taylorEStar φ lam s g z = taylorOp3 (opEStar φ lam) s g z := by rfl
/-- Third-order Taylor operator for the potential-kick adjoint `opBStar U`. -/
def taylorBStar (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (g : RegimeState d m → ℝ) :
    RegimeState d m → ℝ := taylorOp3 (opBStar U) s g
/-- Definitional unfolding of `taylorBStar`. -/
theorem taylorBStar_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (g : RegimeState d m → ℝ) : taylorBStar U s g = taylorOp3 (opBStar U) s g := by rfl
/-- Pointwise evaluation of `taylorBStar`. -/
@[simp, grind =] theorem taylorBStar_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) :
    taylorBStar U s g z = taylorOp3 (opBStar U) s g z := by rfl
/-- Composed third-order algebraic SEBES adjoint Taylor operator
`T_S^*(h/2) T_E^*(h/2) T_B^*(h) T_E^*(h/2) T_S^*(h/2)`. -/
def sebesTaylorStar (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  taylorSStar Q (h / 2) (taylorEStar φ lam (h / 2)
    (taylorBStar U h (taylorEStar φ lam (h / 2) (taylorSStar Q (h / 2) g))))
/-- Definitional unfolding of `sebesTaylorStar`. -/
theorem sebesTaylorStar_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) : sebesTaylorStar U Q φ lam h g = taylorSStar Q (h / 2)
      (taylorEStar φ lam (h / 2)
        (taylorBStar U h (taylorEStar φ lam (h / 2) (taylorSStar Q (h / 2) g)))) := by rfl
/-- Pointwise evaluation of `sebesTaylorStar`. -/
@[simp, grind =] theorem sebesTaylorStar_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) : sebesTaylorStar U Q φ lam h g z =
      taylorSStar Q (h / 2) (taylorEStar φ lam (h / 2)
        (taylorBStar U h (taylorEStar φ lam (h / 2) (taylorSStar Q (h / 2) g)))) z := by rfl
/-- Remainder `R_1^*(h) g` of the third-order algebraic SEBES adjoint expansion. -/
def sebesRem1Star (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  sebesTaylorStar U Q φ lam h g -
    (g + h • opAStar U Q φ lam g + (h ^ 2 / 2) • (opAStar U Q φ lam)^[2] g +
      h ^ 3 • ((1 / 6 : ℝ) • (opAStar U Q φ lam)^[3] g + opSStar_cal U Q φ lam g))
/-- Definitional unfolding of `sebesRem1Star`. -/
theorem sebesRem1Star_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) : sebesRem1Star U Q φ lam h g = sebesTaylorStar U Q φ lam h g -
      (g + h • opAStar U Q φ lam g + (h ^ 2 / 2) • (opAStar U Q φ lam)^[2] g +
        h ^ 3 • ((1 / 6 : ℝ) • (opAStar U Q φ lam)^[3] g + opSStar_cal U Q φ lam g)) := by rfl
/-- Pointwise evaluation of `sebesRem1Star`. -/
@[simp, grind =] theorem sebesRem1Star_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (g : RegimeState d m → ℝ) (z : RegimeState d m) :
    sebesRem1Star U Q φ lam h g z = sebesTaylorStar U Q φ lam h g z -
      (g z + h * opAStar U Q φ lam g z + (h ^ 2 / 2) * (opAStar U Q φ lam)^[2] g z +
        h ^ 3 * ((1 / 6 : ℝ) * (opAStar U Q φ lam)^[3] g z + opSStar_cal U Q φ lam g z)) := by rfl

private def tcCoeff : Fin 4 → ℝ | 0 => 1 | 1 => 1 | 2 => 1 / 2 | 3 => 1 / 6
private lemma taylorOp3_eq_sum {X : Type*} (F : (X → ℝ) → (X → ℝ)) (s : ℝ) (g : X → ℝ) :
    taylorOp3 F s g = ∑ k : Fin 4, (tcCoeff k * s ^ k.1) • F^[k.1] g := by
  ext z; rw [taylorOp3_apply, Finset.sum_apply, Fin.sum_univ_four]; simp [tcCoeff]; ring

private structure SubPred {X : Type*} (P : (X → ℝ) → Prop) : Prop where
  zero : P 0
  add : ∀ {f₁ f₂}, P f₁ → P f₂ → P (f₁ + f₂)
  smul : ∀ (c : ℝ) {f}, P f → P (c • f)
private structure LinOn {X : Type*} (P : (X → ℝ) → Prop) (F : (X → ℝ) → (X → ℝ)) : Prop where
  zero : F 0 = 0
  add : ∀ {f₁ f₂}, P f₁ → P f₂ → F (f₁ + f₂) = F f₁ + F f₂
  smul : ∀ (c : ℝ) {f}, P f → F (c • f) = c • F f
private lemma LinOn.sub {X : Type*} {P : (X → ℝ) → Prop} {F : (X → ℝ) → (X → ℝ)}
    (hP : SubPred P) (hF : LinOn P F) {f₁ f₂} (h1 : P f₁) (h2 : P f₂) :
    F (f₁ - f₂) = F f₁ - F f₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, hF.add h1 (hP.smul _ h2), hF.smul _ h2, neg_one_smul,
    ← sub_eq_add_neg]
private lemma SubPred.finset_sum {X ι : Type*} {P : (X → ℝ) → Prop} (hP : SubPred P)
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hP.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma LinOn.finset_sum {X ι : Type*} {P : (X → ℝ) → Prop} {F : (X → ℝ) → (X → ℝ)}
    (hP : SubPred P) (hF : LinOn P F) (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, P (f i)) :
    F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hF.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.add (hf a (Finset.mem_insert_self a s))
      (hP.finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma LinOn.iter_sum_smul {X ι : Type*} {P : (X → ℝ) → Prop} {F : (X → ℝ) → (X → ℝ)}
    (hP : SubPred P) (hF : LinOn P F) (n : ℕ) (s : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ)
    (h : ∀ k < n, ∀ i ∈ s, P (F^[k] (f i))) :
    F^[n] (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • F^[n] (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih fun k hk i hi ↦ h k (Nat.lt_succ_of_lt hk) i hi,
      hF.finset_sum hP s fun i hi ↦ hP.smul _ (h n (Nat.lt_succ_self n) i hi)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hF.smul _ (h n (Nat.lt_succ_self n) i hi), ← Function.iterate_succ_apply' F n (f i)]
private lemma LinOn.sum_smul {X ι : Type*} {P : (X → ℝ) → Prop} {F : (X → ℝ) → (X → ℝ)}
    (hP : SubPred P) (hF : LinOn P F) (s : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ)
    (h : ∀ i ∈ s, P (f i)) : F (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • F (f i) := by
  simpa only [Function.iterate_one] using hF.iter_sum_smul hP 1 s c f fun k hk i hi ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact h i hi
private lemma linOn_taylorOp3 {X : Type*} {F : (X → ℝ) → (X → ℝ)}
    (hF : LinOn (fun _ ↦ True) F) (s : ℝ) : LinOn (fun _ ↦ True) (taylorOp3 F s) := by
  have hT : SubPred (fun _ : X → ℝ ↦ True) := ⟨trivial, fun _ _ ↦ trivial, fun _ {_} _ ↦ trivial⟩
  have hadd : ∀ n f₁ f₂, F^[n] (f₁ + f₂) = F^[n] f₁ + F^[n] f₂ := fun n f₁ f₂ ↦ by
    simpa [Fin.sum_univ_two] using hF.iter_sum_smul hT n (Finset.univ : Finset (Fin 2))
      (fun _ ↦ 1) ![f₁, f₂] fun _ _ _ _ ↦ trivial
  have hsm : ∀ n c f, F^[n] (c • f) = c • F^[n] f := fun n c f ↦ by
    simpa using hF.iter_sum_smul hT n ({()} : Finset Unit) (fun _ ↦ c) (fun _ ↦ f)
      fun _ _ _ _ ↦ trivial
  refine ⟨by ext z; simp only [taylorOp3_apply, show ∀ n, F^[n] 0 = 0 from fun n ↦ by
        simpa [zero_smul] using hsm n 0 0, hF.zero, Pi.zero_apply]; ring,
    fun _ _ ↦ by
      ext z; simp only [taylorOp3_apply, Pi.add_apply, hF.add trivial trivial, hadd]; ring,
    fun c {_} _ ↦ by
      ext z; simp only [taylorOp3_apply, Pi.smul_apply, smul_eq_mul, hF.smul c trivial, hsm]; ring⟩

private lemma doubleCommOp_sum_smul {X ι : Type*} {P : (X → ℝ) → Prop} {F G : (X → ℝ) → (X → ℝ)}
    (hP : SubPred P) (hF : LinOn P F) (hG : LinOn P G) (s : Finset ι) (c : ι → ℝ)
    (f : ι → X → ℝ) (h : ∀ i ∈ s, P (f i) ∧ P (F (f i)) ∧ P (G (f i)) ∧ P (F (F (f i))) ∧
      P (F (G (f i))) ∧ P (G (F (f i)))) :
    commOp F (commOp F G) (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i • commOp F (commOp F G) (f i) := by
  have hcm : ∀ g : ι → X → ℝ, (∀ i ∈ s, P (g i) ∧ P (F (g i)) ∧ P (G (g i))) →
      commOp F G (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • commOp F G (g i) := fun g hg ↦ by
    rw [commOp_def, hG.sum_smul hP s c g fun i hi ↦ (hg i hi).1,
      hF.sum_smul hP s c _ fun i hi ↦ (hg i hi).2.2,
      hF.sum_smul hP s c g fun i hi ↦ (hg i hi).1,
      hG.sum_smul hP s c _ fun i hi ↦ (hg i hi).2.1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [commOp_def, smul_sub]
  rw [commOp_def, hcm f fun i hi ↦ ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1⟩,
    hF.sum_smul hP s c f fun i hi ↦ (h i hi).1,
    hcm (fun i ↦ F (f i)) fun i hi ↦ ⟨(h i hi).2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2⟩,
    hF.sum_smul hP s c _ fun i hi ↦ by
      rw [commOp_def, sub_eq_add_neg, ← neg_one_smul ℝ]
      exact hP.add (h i hi).2.2.2.2.1 (hP.smul _ (h i hi).2.2.2.2.2), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show commOp F (commOp F G) (f i) = F (commOp F G (f i)) - commOp F G (F (f i)) from
      commOp_def .., smul_sub]

private lemma strang3_expansion {α : Type*} {P : (α → ℝ) → Prop} {X Y : (α → ℝ) → (α → ℝ)}
    (hP : SubPred P) (hX : LinOn P X) (hY : LinOn P Y) {g : α → ℝ}
    (hXY : ∀ (a b c : Fin 4), a.1 < 3 → P (X^[a.1] (Y^[b.1] (X^[c.1] g)))) (h : ℝ) :
    taylorOp3 X (h / 2) (taylorOp3 Y h (taylorOp3 X (h / 2) g)) =
      g + h • (Y g + X g) + (h ^ 2 / 2) • (fun f ↦ Y f + X f)^[2] g +
        h ^ 3 • ((1 / 6 : ℝ) • (fun f ↦ Y f + X f)^[3] g +
          ((1 / 12 : ℝ) • commOp Y (commOp Y X) g - (1 / 24 : ℝ) • commOp X (commOp X Y) g)) +
      ∑ t ∈ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
        (fun t ↦ 4 ≤ t.1.1 + t.2.1.1 + t.2.2.1),
        ((tcCoeff t.1 * (1 / 2) ^ t.1.1 * tcCoeff t.2.1 * tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1) *
          h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) • X^[t.1.1] (Y^[t.2.1.1] (X^[t.2.2.1] g)) := by
  have hX1 : P (X g) := by simpa using hXY 1 0 0 (by decide)
  have hY1 : P (Y g) := by simpa using hXY 0 1 0 (by decide)
  have hXX : P (X (X g)) := by simpa [Function.iterate_succ_apply'] using hXY 2 0 0 (by decide)
  have hXY1 : P (X (Y g)) := by simpa using hXY 1 1 0 (by decide)
  have hYX : P (Y (X g)) := by simpa using hXY 0 1 1 (by decide)
  have hYY : P (Y (Y g)) := by simpa [Function.iterate_succ_apply'] using hXY 0 2 0 (by decide)
  have htriple : taylorOp3 X (h / 2) (taylorOp3 Y h (taylorOp3 X (h / 2) g)) =
      ∑ t : Fin 4 × Fin 4 × Fin 4,
        ((tcCoeff t.1 * (1 / 2) ^ t.1.1 * tcCoeff t.2.1 * tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1) *
          h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) • X^[t.1.1] (Y^[t.2.1.1] (X^[t.2.2.1] g)) := by
    rw [taylorOp3_eq_sum X (h / 2), taylorOp3_eq_sum Y h, taylorOp3_eq_sum X (h / 2)]
    have hmid : ∀ b : Fin 4, Y^[b.1] (∑ c : Fin 4, (tcCoeff c * (h / 2) ^ c.1) • X^[c.1] g) =
        ∑ c : Fin 4, (tcCoeff c * (h / 2) ^ c.1) • Y^[b.1] (X^[c.1] g) := fun b ↦
      hY.iter_sum_smul hP b.1 Finset.univ _ _ fun k hk c _ ↦ by
        simpa using hXY 0 ⟨k, lt_trans hk b.2⟩ c (by decide)
    simp_rw [hmid, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
    have hout : ∀ a : Fin 4, X^[a.1] (∑ p : Fin 4 × Fin 4,
          (tcCoeff p.1 * h ^ p.1.1 * (tcCoeff p.2 * (h / 2) ^ p.2.1)) • Y^[p.1.1] (X^[p.2.1] g)) =
        ∑ p : Fin 4 × Fin 4, (tcCoeff p.1 * h ^ p.1.1 * (tcCoeff p.2 * (h / 2) ^ p.2.1)) •
          X^[a.1] (Y^[p.1.1] (X^[p.2.1] g)) := fun a ↦
      hX.iter_sum_smul hP a.1 Finset.univ _ _ fun k hk p _ ↦
        hXY ⟨k, lt_trans hk a.2⟩ p.1 p.2 (lt_of_lt_of_le hk (Nat.le_of_lt_succ a.2))
    simp_rw [hout, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun t _ ↦ by
      congr 1; simp only [div_eq_mul_inv, mul_pow, pow_add]; ring
  rw [htriple, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.1.1 + t.2.1.1 + t.2.2.1 ≤ 3),
    show (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 ↦ ¬t.1.1 + t.2.1.1 + t.2.2.1 ≤ 3) =
      Finset.univ.filter (fun t : Fin 4 × Fin 4 × Fin 4 ↦ 4 ≤ t.1.1 + t.2.1.1 + t.2.2.1) from by
        ext t; simp; omega]
  congr 1
  have hM2 : (fun f ↦ Y f + X f)^[2] g = Y (Y g) + Y (X g) + (X (Y g) + X (X g)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hY.add hY1 hX1, hX.add hY1 hX1]
  have hM3 : (fun f ↦ Y f + X f)^[3] g =
      (Y (Y (Y g)) + Y (Y (X g)) + (Y (X (Y g)) + Y (X (X g)))) +
      (X (Y (Y g)) + X (Y (X g)) + (X (X (Y g)) + X (X (X g)))) := by
    rw [Function.iterate_succ_apply', hM2, hY.add (hP.add hYY hYX) (hP.add hXY1 hXX),
      hY.add hYY hYX, hY.add hXY1 hXX, hX.add (hP.add hYY hYX) (hP.add hXY1 hXX),
      hX.add hYY hYX, hX.add hXY1 hXX]
  have hf3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  ext z
  rw [hM2, hM3, show commOp Y (commOp Y X) g =
      Y (Y (X g)) - Y (X (Y g)) - (Y (X (Y g)) - X (Y (Y g))) by
        simp only [commOp_def, hY.sub hP hYX hXY1],
    show commOp X (commOp X Y) g = X (X (Y g)) - X (Y (X g)) - (X (Y (X g)) - Y (X (X g))) by
      simp only [commOp_def, hX.sub hP hXY1 hYX], Finset.sum_apply, Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, hf3, tcCoeff,
    Nat.reduceAdd, Nat.reduceLeDiff, ite_true, ite_false, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Function.iterate_zero, id_eq, Function.iterate_succ_apply']; ring

private lemma normL1V_finset_sum_smul_le {ι : Type*} {U : Fin m → Vel d → ℝ}
    {Q : Vel d → Matrix (Fin m) (Fin m) ℝ} {a b c : ℝ} (h3 : IsAssumption3 U Q a b c)
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) (s : Finset ι) (w : ι → ℝ)
    (f : ι → RegimeState d m → ℝ) (hf : ∀ t ∈ s, IsGibbsPolySmooth U Q 0 (f t)) :
    IsGibbsPolySmooth U Q 0 (∑ t ∈ s, w t • f t) ∧ InL1V (lyapunovQuad a b c) (∑ t ∈ s, w t • f t) ∧
      normL1V (lyapunovQuad a b c) (∑ t ∈ s, w t • f t) ≤
        ∑ t ∈ s, |w t| * normL1V (lyapunovQuad a b c) (f t) := by
  have hsm : IsGibbsPolySmooth U Q 0 (∑ t ∈ s, w t • f t) := by
    rw [show (∑ t ∈ s, w t • f t) = fun z ↦ ∑ t ∈ s, (w t • f t) z from
      funext fun z ↦ Finset.sum_apply z s _]
    exact isGibbsPolySmooth_finset_sum s fun t ht ↦ (hf t ht).smul (w t)
  have hin := hsm.inL1V h3 ha hb hdisc; refine ⟨hsm, hin, ?_⟩
  simp only [normL1V_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hti : ∀ t ∈ s, Integrable (fun p : PhaseSpace d ↦
      |w t| * (|f t (p, i)| * (1 + lyapunovQuad a b c p))) volume := fun t ht ↦
    (inL1V_iff.mp ((hf t ht).inL1V h3 ha hb hdisc) i).const_mul |w t|
  refine (integral_mono (inL1V_iff.mp hin i) (integrable_finsetSum s hti) fun p ↦ ?_).trans
    (by rw [integral_finsetSum s hti]; exact le_of_eq (Finset.sum_congr rfl fun t _ ↦
      integral_const_mul _ _))
  have hW := (lyapunovW_pos ha hb hdisc p).le; rw [Finset.sum_apply]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hW).trans (le_of_eq ?_)
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, lyapunovW_apply]; ring

private lemma exists_normL1V_le_h4 {ι : Type*} {U : Fin m → Vel d → ℝ}
    {Q : Vel d → Matrix (Fin m) (Fin m) ℝ} {a b c : ℝ} (h3 : IsAssumption3 U Q a b c)
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) (s : Finset ι) (coeff : ι → ℝ)
    (deg : ι → ℕ) (f : ι → RegimeState d m → ℝ) (hdeg : ∀ t ∈ s, 4 ≤ deg t)
    (hf : ∀ t ∈ s, IsGibbsPolySmooth U Q 0 (f t)) :
    ∃ C ≥ 0, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      IsGibbsPolySmooth U Q 0 (∑ t ∈ s, (coeff t * h ^ deg t) • f t) ∧
      InL1V (lyapunovQuad a b c) (∑ t ∈ s, (coeff t * h ^ deg t) • f t) ∧
      normL1V (lyapunovQuad a b c) (∑ t ∈ s, (coeff t * h ^ deg t) • f t) ≤ C * h ^ 4 := by
  refine ⟨∑ t ∈ s, |coeff t| * normL1V (lyapunovQuad a b c) (f t), Finset.sum_nonneg fun t _ ↦
    mul_nonneg (abs_nonneg _) (normL1V_nonneg (lyapunovQuad_nonneg ha hb hdisc) _),
    fun h hh0 hh1 ↦ ?_⟩
  obtain ⟨hsm, hin, hle⟩ :=
    normL1V_finset_sum_smul_le h3 ha hb hdisc s (fun t ↦ coeff t * h ^ deg t) f hf
  refine ⟨hsm, hin, hle.trans (by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
    have hp := pow_le_pow_of_le_one hh0 hh1 (hdeg t ht)
    have hn := normL1V_nonneg (lyapunovQuad_nonneg ha hb hdisc) (f t)
    calc |coeff t| * h ^ deg t * normL1V (lyapunovQuad a b c) (f t)
        ≤ |coeff t| * h ^ 4 * normL1V (lyapunovQuad a b c) (f t) := by gcongr
      _ = |coeff t| * normL1V (lyapunovQuad a b c) (f t) * h ^ 4 := by ring)⟩

private lemma iter_smooth_same {U : Fin m → Vel d → ℝ} {Q : Vel d → Matrix (Fin m) (Fin m) ℝ}
    {F : (RegimeState d m → ℝ) → (RegimeState d m → ℝ)}
    (hstep : ∀ {k f}, k ≤ 7 → IsGibbsPolySmooth U Q k f → IsGibbsPolySmooth U Q k (F f)) :
    ∀ (n k : ℕ) {f}, k ≤ 7 → IsGibbsPolySmooth U Q k f → IsGibbsPolySmooth U Q k (F^[n] f)
  | 0, _, _, _, hf => hf
  | n + 1, k, _, hk, hf => by
      rw [Function.iterate_succ_apply']; exact hstep hk (iter_smooth_same hstep n k hk hf)

private lemma iter_smooth_dec {U : Fin m → Vel d → ℝ} {Q : Vel d → Matrix (Fin m) (Fin m) ℝ}
    {F : (RegimeState d m → ℝ) → (RegimeState d m → ℝ)}
    (hstep : ∀ {k f}, k ≤ 7 → IsGibbsPolySmooth U Q (k + 1) f → IsGibbsPolySmooth U Q k (F f)) :
    ∀ (n k₁ k₂ : ℕ) {f}, k₁ + n ≤ k₂ → k₂ ≤ 7 → IsGibbsPolySmooth U Q k₂ f →
      IsGibbsPolySmooth U Q k₁ (F^[n] f)
  | 0, _, _, _, hle, _, hf => hf.mono (by omega)
  | n + 1, k₁, k₂, _, hle, hk₂, hf => by
      rw [Function.iterate_succ_apply']
      exact hstep (by omega) (iter_smooth_dec hstep n (k₁ + 1) k₂ (by omega) hk₂ hf)

/-- `taylorSStar` preserves `IsGibbsPolySmooth U Q nx` for `nx ≤ 7`. -/
theorem IsGibbsPolySmooth.taylorSStar {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {nx : ℕ} (hnx : nx ≤ 7)
    (hQ : ∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) (s : ℝ) {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) : IsGibbsPolySmooth U Q nx (taylorSStar Q s g) := by
  have hSit := iter_smooth_same (U := U) (Q := Q)
    (F := arxiv_2606_13234.opSStar Q) fun hk hf ↦ hf.opSStar (by omega) hQ
  rw [taylorSStar_def, taylorOp3_eq_sum,
    show (∑ j : Fin 4, (tcCoeff j * s ^ j.1) • (arxiv_2606_13234.opSStar Q)^[j.1] g) =
      fun z ↦ ∑ j : Fin 4, ((tcCoeff j * s ^ j.1) •
        (arxiv_2606_13234.opSStar Q)^[j.1] g) z from
        funext fun z ↦ Finset.sum_apply z _ _]
  exact isGibbsPolySmooth_finset_sum Finset.univ fun j _ ↦ (hSit j.1 nx hnx hg).smul _

/-- `taylorBStar` preserves `IsGibbsPolySmooth U Q nx` for `nx ≤ 7`. -/
theorem IsGibbsPolySmooth.taylorBStar {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {nx : ℕ} (hnx : nx ≤ 7)
    (hU : ∀ i, ContDiff ℝ 8 (U i)) (s : ℝ) {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) : IsGibbsPolySmooth U Q nx (taylorBStar U s g) := by
  have hBit := iter_smooth_same (U := U) (Q := Q)
    (F := arxiv_2606_13234.opBStar U) fun hk hf ↦ (hf.opBStar hU).mono (le_min le_rfl hk)
  rw [taylorBStar_def, taylorOp3_eq_sum,
    show (∑ j : Fin 4, (tcCoeff j * s ^ j.1) • (arxiv_2606_13234.opBStar U)^[j.1] g) =
      fun z ↦ ∑ j : Fin 4, ((tcCoeff j * s ^ j.1) •
        (arxiv_2606_13234.opBStar U)^[j.1] g) z from
        funext fun z ↦ Finset.sum_apply z _ _]
  exact isGibbsPolySmooth_finset_sum Finset.univ fun j _ ↦ (hBit j.1 nx hnx hg).smul _

/-- `taylorEStar` maps `IsGibbsPolySmooth U Q (nx + 3)` to `IsGibbsPolySmooth U Q nx` for
`nx + 3 ≤ 7`. -/
theorem IsGibbsPolySmooth.taylorEStar {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {nx : ℕ} (hnx : nx + 3 ≤ 7)
    (hU : ∀ i, ContDiff ℝ 8 (U i)) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (lam s : ℝ) {g : RegimeState d m → ℝ} (hg : IsGibbsPolySmooth U Q (nx + 3) g) :
    IsGibbsPolySmooth U Q nx (taylorEStar φ lam s g) := by
  have hEit := iter_smooth_dec (U := U) (Q := Q)
    (F := arxiv_2606_13234.opEStar φ lam) fun hk hf ↦ hf.opEStar hk hU hφ0 hφpi
  rw [taylorEStar_def, taylorOp3_eq_sum,
    show (∑ j : Fin 4, (tcCoeff j * s ^ j.1) • (arxiv_2606_13234.opEStar φ lam)^[j.1] g) =
      fun z ↦ ∑ j : Fin 4, ((tcCoeff j * s ^ j.1) •
        (arxiv_2606_13234.opEStar φ lam)^[j.1] g) z from
        funext fun z ↦ Finset.sum_apply z _ _]
  exact isGibbsPolySmooth_finset_sum Finset.univ fun j _ ↦
    (hEit j.1 nx (nx + 3) (by omega) hnx hg).smul _

/-- Algebraic third-order SEBES adjoint Taylor expansion on the stationary Boltzmann density
`ρ = boltzmannDensity U α`: `A^* ρ = (A^*)^2 ρ = (A^*)^3 ρ = 0`, `S^*_cal ρ ∈ IsGibbsPolySmooth 2`
(hence `InL1V`), and the remainder `sebesRem1Star` satisfies `‖R_1^*(h) ρ‖_{L^{1,V}} ≤ C₁ h^4`
uniformly for `0 ≤ h ≤ 1`. -/
theorem sebesTaylorStar_expansion_boltzmannDensity
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c φ lam : ℝ}
    (h3 : IsAssumption3 U Q a b c) (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hstat : IsStationarySwitching U α Q) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    let ρ := boltzmannDensity U α
    (opAStar U Q φ lam ρ = 0 ∧ (opAStar U Q φ lam)^[2] ρ = 0 ∧ (opAStar U Q φ lam)^[3] ρ = 0) ∧
    (IsGibbsPolySmooth U Q 2 (opSStar_cal U Q φ lam ρ) ∧
      InL1V (lyapunovQuad a b c) (opSStar_cal U Q φ lam ρ)) ∧
    (∃ C₁ ≥ 0, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      InL1V (lyapunovQuad a b c) (sebesRem1Star U Q φ lam h ρ) ∧
      normL1V (lyapunovQuad a b c) (sebesRem1Star U Q φ lam h ρ) ≤ C₁ * h ^ 4) := by
  intro ρ
  let B := opBStar U; let E := opEStar (d := d) (m := m) φ lam; let S := opSStar Q
  let M := fun f : RegimeState d m → ℝ ↦ B f + E f; let A := opAStar U Q φ lam
  have hS0 : S 0 = 0 := funext fun z ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opSStar_smul Q 0 (0 : RegimeState d m → ℝ) z
  have hB0 : B 0 = 0 := funext fun ⟨p, i⟩ ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opBStar_smul U 0 (0 : RegimeState d m → ℝ) p i
  have hE0 : E 0 = 0 := funext fun ⟨p, i⟩ ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opEStar_smul φ lam 0 (0 : RegimeState d m → ℝ) p i
  have hA0 : A 0 = 0 := funext fun z ↦ by
    dsimp only [A]; rw [opAStar_def, show opBStar U 0 z = 0 from congrFun hB0 z,
      show opEStar φ lam 0 z = 0 from congrFun hE0 z,
      show opSStar Q 0 z = 0 from congrFun hS0 z]; simp
  have hAρ : A ρ = 0 := funext fun z ↦ opAStar_boltzmannDensity_eq_zero
    (fun i ↦ (h3.contDiff_U i).of_le (by norm_cast)) α hφ0 hφpi lam hstat z
  have hA2ρ : A^[2] ρ = 0 := by rw [Function.iterate_succ_apply', Function.iterate_one, hAρ, hA0]
  have hA3ρ : A^[3] ρ = 0 := by rw [Function.iterate_succ_apply', hA2ρ, hA0]
  have hρ7 : IsGibbsPolySmooth U Q 7 ρ := isGibbsPolySmooth_boltzmannDensity U Q α 7
  have hScal : IsGibbsPolySmooth U Q 2 (opSStar_cal U Q φ lam ρ) :=
    (isGibbsPolySmooth_boltzmannDensity U Q α 4).opSStar_cal (by omega)
      h3.contDiff_U h3.contDiff_Q hφ0 hφpi
  refine ⟨⟨hAρ, hA2ρ, hA3ρ⟩, ⟨hScal, hScal.inL1V h3 ha hb hdisc⟩, ?_⟩
  let P := IsGibbsPolySmooth U Q 1
  have hP : SubPred P := ⟨isGibbsPolySmooth_zero U Q 1, fun h1 h2 ↦ h1.add h2,
    fun c {_} hf ↦ hf.smul c⟩
  have hStrue : LinOn (fun _ ↦ True) S := ⟨hS0, fun _ _ ↦ funext fun z ↦ opSStar_add Q _ _ z,
    fun c {_} _ ↦ funext fun z ↦ opSStar_smul Q c _ z⟩
  have hS : LinOn P S := ⟨hS0, fun _ _ ↦ hStrue.add trivial trivial,
    fun c {_} _ ↦ hStrue.smul c trivial⟩
  have hB : LinOn P B := ⟨hB0, fun h1 h2 ↦ funext fun ⟨p, i⟩ ↦ opBStar_add U
    (differentiableAt_vel_of_isGibbsPolySmooth h1 p i)
    (differentiableAt_vel_of_isGibbsPolySmooth h2 p i),
    fun c {_} _ ↦ funext fun ⟨p, i⟩ ↦ opBStar_smul U c _ p i⟩
  have hE : LinOn P E := ⟨hE0, fun h1 h2 ↦ funext fun ⟨p, i⟩ ↦ opEStar_add φ lam
    (differentiableAt_pos_of_isGibbsPolySmooth h3.contDiff_U h1 p i)
    (differentiableAt_pos_of_isGibbsPolySmooth h3.contDiff_U h2 p i)
    (integrable_opRStar_kernel_of_isGibbsPolySmooth hφ0 hφpi h1 p i)
    (integrable_opRStar_kernel_of_isGibbsPolySmooth hφ0 hφpi h2 p i),
    fun c {_} _ ↦ funext fun ⟨p, i⟩ ↦ opEStar_smul φ lam c _ p i⟩
  have hM : LinOn P M := ⟨by simp [M, hB0, hE0],
    fun h1 h2 ↦ by simp only [M, hB.add h1 h2, hE.add h1 h2]; ext z; simp; ring,
    fun c {_} hf ↦ by simp only [M, hB.smul c hf, hE.smul c hf, smul_add]⟩
  have hSit := iter_smooth_same (U := U) (Q := Q) (F := S) fun hk hf ↦
    hf.opSStar (by omega) h3.contDiff_Q
  have hBit := iter_smooth_same (U := U) (Q := Q) (F := B) fun hk hf ↦
    (hf.opBStar h3.contDiff_U).mono (le_min le_rfl hk)
  have hEit := iter_smooth_dec (U := U) (Q := Q) (F := E) fun hk hf ↦
    hf.opEStar hk h3.contDiff_U hφ0 hφpi
  have hMit := iter_smooth_dec (U := U) (Q := Q) (F := M) fun hk hf ↦
    ((hf.mono (Nat.le_succ _)).opBStar h3.contDiff_U |>.mono (le_min le_rfl hk)).add
      (hf.opEStar hk h3.contDiff_U hφ0 hφpi)
  let D_EB : (RegimeState d m → ℝ) → (RegimeState d m → ℝ) := fun f ↦
    (1 / 12 : ℝ) • commOp B (commOp B E) f - (1 / 24 : ℝ) • commOp E (commOp E B) f
  let hi3 : Finset (Fin 4 × Fin 4 × Fin 4) :=
    Finset.univ.filter fun t ↦ 4 ≤ t.1.1 + t.2.1.1 + t.2.2.1
  let hi2 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ 1 ≤ p.1.1 + p.2.1
  let hi5 : Finset (Fin 4 × (Fin 4 × Fin 4 × Fin 4) × Fin 4) := Finset.univ ×ˢ (hi3 ×ˢ Finset.univ)
  let c3 (t : Fin 4 × Fin 4 × Fin 4) : ℝ :=
    tcCoeff t.1 * (1 / 2) ^ t.1.1 * tcCoeff t.2.1 * tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1
  let c2 (p : Fin 4 × Fin 4) : ℝ := tcCoeff p.1 * (1 / 2) ^ p.1.1 * (tcCoeff p.2 * (1 / 2) ^ p.2.1)
  let c5 (q : Fin 4 × (Fin 4 × Fin 4 × Fin 4) × Fin 4) : ℝ :=
    tcCoeff q.1 * (1 / 2) ^ q.1.1 * c3 q.2.1 * (tcCoeff q.2.2 * (1 / 2) ^ q.2.2.1)
  let R1 (h : ℝ) := ∑ t ∈ hi3,
    (c3 t * h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) • S^[t.1.1] (M^[t.2.1.1] (S^[t.2.2.1] ρ))
  let R2 (h : ℝ) := ∑ p ∈ hi2, (c2 p * h ^ (3 + p.1.1 + p.2.1)) • S^[p.1.1] (D_EB (S^[p.2.1] ρ))
  let R3 (h : ℝ) := ∑ q ∈ hi5,
    (c5 q * h ^ (q.1.1 + (q.2.1.1.1 + q.2.1.2.1.1 + q.2.1.2.2.1) + q.2.2.1)) •
      S^[q.1.1] (E^[q.2.1.1.1] (B^[q.2.1.2.1.1] (E^[q.2.1.2.2.1] (S^[q.2.2.1] ρ))))
  have hDEB_sm : ∀ {f}, IsGibbsPolySmooth U Q 7 f → IsGibbsPolySmooth U Q 5 (D_EB f) :=
    fun {f} hf ↦ (((hBit 1 5 (by omega) ((hBit 1 5 (by omega) (hEit 1 5 7 (by omega) le_rfl hf)).sub
        (hEit 1 5 7 (by omega) le_rfl (hBit 1 7 le_rfl hf)))).sub
      ((hBit 1 5 (by omega) (hEit 1 5 7 (by omega) le_rfl (hBit 1 7 le_rfl hf))).sub
        (hEit 1 5 7 (by omega) le_rfl (hBit 2 7 le_rfl hf)))).smul _).sub
    (((hEit 1 5 6 (by omega) (by omega) ((hEit 1 6 7 (by omega) le_rfl (hBit 1 7 le_rfl hf)).sub
        (hBit 1 6 (by omega) (hEit 1 6 7 (by omega) le_rfl hf)))).sub
      ((hEit 1 5 6 (by omega) (by omega)
        (hBit 1 6 (by omega) (hEit 1 6 7 (by omega) le_rfl hf))).sub
        (hBit 1 5 (by omega) (hEit 2 5 7 (by omega) le_rfl hf)))).smul _)
  obtain ⟨C1, hC10, hC1⟩ := exists_normL1V_le_h4 h3 ha hb hdisc hi3 c3
    (fun t ↦ t.1.1 + t.2.1.1 + t.2.2.1) (fun t ↦ S^[t.1.1] (M^[t.2.1.1] (S^[t.2.2.1] ρ)))
    (fun t ht ↦ (Finset.mem_filter.mp ht).2) fun t _ ↦
      hSit t.1.1 0 (by omega) (hMit t.2.1.1 0 7 (by omega) le_rfl (hSit t.2.2.1 7 le_rfl hρ7))
  obtain ⟨C2, hC20, hC2⟩ := exists_normL1V_le_h4 h3 ha hb hdisc hi2 c2
    (fun p ↦ 3 + p.1.1 + p.2.1) (fun p ↦ S^[p.1.1] (D_EB (S^[p.2.1] ρ)))
    (fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega) fun p _ ↦
      (hSit p.1.1 5 (by omega) (hDEB_sm (hSit p.2.1 7 le_rfl hρ7))).mono (Nat.zero_le _)
  obtain ⟨C3, hC30, hC3⟩ := exists_normL1V_le_h4 h3 ha hb hdisc hi5 c5
    (fun q ↦ q.1.1 + (q.2.1.1.1 + q.2.1.2.1.1 + q.2.1.2.2.1) + q.2.2.1)
    (fun q ↦ S^[q.1.1] (E^[q.2.1.1.1] (B^[q.2.1.2.1.1] (E^[q.2.1.2.2.1] (S^[q.2.2.1] ρ)))))
    (fun q hq ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).2).1).2
      omega)
    fun q _ ↦ hSit q.1.1 0 (by omega) (hEit q.2.1.1.1 0 (7 - q.2.1.2.2.1) (by omega) (by omega)
      (hBit q.2.1.2.1.1 (7 - q.2.1.2.2.1) (by omega)
        (hEit q.2.1.2.2.1 (7 - q.2.1.2.2.1) 7 (by omega) le_rfl (hSit q.2.2.1 7 le_rfl hρ7))))
  refine ⟨C1 + C2 + C3, by linarith, fun h hh0 hh1 ↦ ?_⟩
  let u := taylorSStar Q (h / 2) ρ
  have hu_eq : u = ∑ j : Fin 4, (tcCoeff j * (h / 2) ^ j.1) • S^[j.1] ρ :=
    taylorOp3_eq_sum S (h / 2) ρ
  have hu7 : IsGibbsPolySmooth U Q 7 u := hρ7.taylorSStar le_rfl h3.contDiff_Q (h / 2)
  have hEBE := strang3_expansion hP hE hB (g := u)
    (fun a b c ha3 ↦ hEit a.1 1 (7 - c.1) (by omega) (by omega)
      (hBit b.1 (7 - c.1) (by omega) (hEit c.1 (7 - c.1) 7 (by omega) le_rfl hu7))) h
  have hSMS := strang3_expansion hP hS hM (g := ρ)
    (fun a b c _ ↦ hSit a.1 1 (by omega) (hMit b.1 1 7 (by omega) le_rfl (hSit c.1 7 le_rfl hρ7))) h
  have hTS_lin : LinOn (fun _ ↦ True) (taylorSStar Q (h / 2)) := linOn_taylorOp3 hStrue (h / 2)
  have hTS_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → RegimeState d m → ℝ),
      taylorSStar Q (h / 2) (∑ t ∈ s, f t) = ∑ t ∈ s, taylorSStar Q (h / 2) (f t) := fun s f ↦
    hTS_lin.finset_sum ⟨trivial, fun _ _ ↦ trivial, fun _ {_} _ ↦ trivial⟩ s fun _ _ ↦ trivial
  have hDEB_sum : D_EB u = ∑ j : Fin 4, (tcCoeff j * (h / 2) ^ j.1) • D_EB (S^[j.1] ρ) := by
    have hc1 := doubleCommOp_sum_smul hP hB hE Finset.univ
      (fun j : Fin 4 ↦ tcCoeff j * (h / 2) ^ j.1) (fun j ↦ S^[j.1] ρ) fun j _ ↦
        ⟨(hSit j.1 7 le_rfl hρ7).mono (by omega),
          (hBit 1 7 le_rfl (hSit j.1 7 le_rfl hρ7)).mono (by omega),
          hEit 1 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7),
          (hBit 2 7 le_rfl (hSit j.1 7 le_rfl hρ7)).mono (by omega),
          hBit 1 1 (by omega) (hEit 1 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)),
          hEit 1 1 7 (by omega) le_rfl (hBit 1 7 le_rfl (hSit j.1 7 le_rfl hρ7))⟩
    have hc2 := doubleCommOp_sum_smul hP hE hB Finset.univ
      (fun j : Fin 4 ↦ tcCoeff j * (h / 2) ^ j.1) (fun j ↦ S^[j.1] ρ) fun j _ ↦
        ⟨(hSit j.1 7 le_rfl hρ7).mono (by omega),
          hEit 1 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7),
          (hBit 1 7 le_rfl (hSit j.1 7 le_rfl hρ7)).mono (by omega),
          hEit 2 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7),
          hEit 1 1 7 (by omega) le_rfl (hBit 1 7 le_rfl (hSit j.1 7 le_rfl hρ7)),
          hBit 1 1 (by omega) (hEit 1 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7))⟩
    ext z; simp only [D_EB, hu_eq, hc1, hc2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmid_eq : h ^ 3 • (taylorSStar Q (h / 2) (D_EB u) - D_EB ρ) = R2 h := by
    have hfull : taylorSStar Q (h / 2) (D_EB u) =
        ∑ p : Fin 4 × Fin 4, ((tcCoeff p.1 * (h / 2) ^ p.1.1) *
          (tcCoeff p.2 * (h / 2) ^ p.2.1)) • S^[p.1.1] (D_EB (S^[p.2.1] ρ)) := by
      rw [hDEB_sum, hTS_sum]
      simp_rw [hTS_lin.smul _ trivial, taylorSStar_def, taylorOp3_eq_sum (opSStar Q) (h / 2),
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ ↦ by congr 1; ring
    rw [hfull, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0 : Fin 4), (0 : Fin 4))),
      show ((tcCoeff 0 * (h / 2) ^ (0 : Fin 4).1) * (tcCoeff 0 * (h / 2) ^ (0 : Fin 4).1)) •
          S^[(0 : Fin 4).1] (D_EB (S^[(0 : Fin 4).1] ρ)) = D_EB ρ by simp [tcCoeff],
      add_sub_cancel_left, Finset.smul_sum,
      show (Finset.univ : Finset (Fin 4 × Fin 4)).erase (0, 0) = hi2 from by
        ext ⟨i, j⟩; simp [hi2, Prod.ext_iff]; omega]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [smul_smul]; congr 1; dsimp only [c2]; simp only [div_eq_mul_inv, mul_pow, pow_add]; ring
  have hebe_eq : taylorSStar Q (h / 2)
      (∑ t ∈ hi3, (c3 t * h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) •
        E^[t.1.1] (B^[t.2.1.1] (E^[t.2.2.1] u))) = R3 h := by
    have hword : ∀ t : Fin 4 × Fin 4 × Fin 4, E^[t.1.1] (B^[t.2.1.1] (E^[t.2.2.1] u)) =
        ∑ j : Fin 4, (tcCoeff j * (h / 2) ^ j.1) •
          E^[t.1.1] (B^[t.2.1.1] (E^[t.2.2.1] (S^[j.1] ρ))) := fun t ↦ by
      rw [hu_eq, hE.iter_sum_smul hP t.2.2.1 Finset.univ _ _ fun k hk j _ ↦
            hEit k 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7),
        hB.iter_sum_smul hP t.2.1.1 Finset.univ _ _ fun k hk j _ ↦
          hBit k 1 (by omega) (hEit t.2.2.1 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)),
        hE.iter_sum_smul hP t.1.1 Finset.univ _ _ fun k hk j _ ↦
          hEit k 1 (7 - t.2.2.1) (by omega) (by omega) (hBit t.2.1.1 (7 - t.2.2.1) (by omega)
            (hEit t.2.2.1 (7 - t.2.2.1) 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)))]
    rw [hTS_sum]
    simp_rw [hTS_lin.smul _ trivial, hword, hTS_sum, hTS_lin.smul _ trivial, taylorSStar_def,
      taylorOp3_eq_sum (opSStar Q) (h / 2), Finset.smul_sum, smul_smul, R3, hi5, Finset.sum_product]
    conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun j _ ↦ by
        congr 1; dsimp only [c5, c3]; simp only [div_eq_mul_inv, mul_pow, pow_add]; ring
  have hM_add_S : (fun f ↦ M f + S f) = A := funext fun f ↦ funext fun z ↦ (opAStar_def ..).symm
  have hrem_eq : sebesRem1Star U Q φ lam h ρ = R1 h + R2 h + R3 h := by
    rw [sebesRem1Star_def, sebesTaylorStar_def, taylorEStar_def, taylorBStar_def, taylorEStar_def,
      hEBE, show u + h • (B u + E u) + (h ^ 2 / 2) • M^[2] u +
          h ^ 3 • ((1 / 6 : ℝ) • M^[3] u + D_EB u) = taylorOp3 M h u + h ^ 3 • D_EB u from by
        ext z; simp [taylorOp3_apply, M, D_EB]; ring,
      hTS_lin.add trivial trivial, hTS_lin.add trivial trivial, hTS_lin.smul _ trivial, hebe_eq,
      ← hmid_eq, show taylorSStar Q (h / 2) (taylorOp3 M h u) = ρ + h • A ρ + (h ^ 2 / 2) • A^[2] ρ
          + h ^ 3 • ((1 / 6 : ℝ) • A^[3] ρ + ((1 / 12 : ℝ) • commOp M (commOp M S) ρ -
            (1 / 24 : ℝ) • commOp S (commOp S M) ρ)) + R1 h from by
        simpa only [u, taylorSStar_def, R1, hi3, c3, hM_add_S,
          show M ρ + S ρ = A ρ from congrFun hM_add_S ρ] using hSMS]
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, opSStar_cal_apply,
      D_EB, M, B, E, S]; ring
  rw [hrem_eq]
  obtain ⟨h1sm, _, h1bd⟩ := hC1 h hh0 hh1; obtain ⟨h2sm, _, h2bd⟩ := hC2 h hh0 hh1
  obtain ⟨h3sm, _, h3bd⟩ := hC3 h hh0 hh1
  have h123 := normL1V_finset_sum_smul_le h3 ha hb hdisc (Finset.univ : Finset (Fin 3))
    (fun _ ↦ 1) ![R1 h, R2 h, R3 h] fun t _ ↦ by fin_cases t <;> simpa using ‹_›
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_smul, abs_one, one_mul] at h123
  exact ⟨h123.2.1, by linarith [h123.2.2]⟩

/-- Uniform $L^{1,V}$ bounds on the four intermediate fourth-order adjoint derivatives appearing
when stripping the five SEBES stages onto `ρ = boltzmannDensity U α` over `0 ≤ h ≤ 1`. -/
theorem exists_uniform_normL1V_sebes_stage_derivs
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c φ lam : ℝ}
    (h3 : IsAssumption3 U Q a b c) (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    let ρ := boltzmannDensity U α
    ∃ B₁ B₂ B₃ B₄ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ B₄ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      let η₁ := taylorSStar Q (h / 2) ρ
      let η₂ := taylorEStar φ lam (h / 2) η₁
      let η₃ := taylorBStar U h η₂
      let η₄ := taylorEStar φ lam (h / 2) η₃
      normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₁) ≤ B₁ ∧
      normL1V (lyapunovQuad a b c) ((opBStar U)^[4] η₂) ≤ B₂ ∧
      normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₃) ≤ B₃ ∧
      normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] η₄) ≤ B₄ := by
  intro ρ
  let B := opBStar U; let E := opEStar (d := d) (m := m) φ lam; let S := opSStar Q
  have hS0 : S 0 = 0 := funext fun z ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opSStar_smul Q 0 (0 : RegimeState d m → ℝ) z
  have hB0 : B 0 = 0 := funext fun ⟨p, i⟩ ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opBStar_smul U 0 (0 : RegimeState d m → ℝ) p i
  have hE0 : E 0 = 0 := funext fun ⟨p, i⟩ ↦ by
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using
      opEStar_smul φ lam 0 (0 : RegimeState d m → ℝ) p i
  let P := IsGibbsPolySmooth U Q 1
  have hP : SubPred P := ⟨isGibbsPolySmooth_zero U Q 1, fun h1 h2 ↦ h1.add h2,
    fun c {_} hf ↦ hf.smul c⟩
  have hS : LinOn P S := ⟨hS0, fun _ _ ↦ funext fun z ↦ opSStar_add Q _ _ z,
    fun c {_} _ ↦ funext fun z ↦ opSStar_smul Q c _ z⟩
  have hB : LinOn P B := ⟨hB0, fun h1 h2 ↦ funext fun ⟨p, i⟩ ↦ opBStar_add U
    (differentiableAt_vel_of_isGibbsPolySmooth h1 p i)
    (differentiableAt_vel_of_isGibbsPolySmooth h2 p i),
    fun c {_} _ ↦ funext fun ⟨p, i⟩ ↦ opBStar_smul U c _ p i⟩
  have hE : LinOn P E := ⟨hE0, fun h1 h2 ↦ funext fun ⟨p, i⟩ ↦ opEStar_add φ lam
    (differentiableAt_pos_of_isGibbsPolySmooth h3.contDiff_U h1 p i)
    (differentiableAt_pos_of_isGibbsPolySmooth h3.contDiff_U h2 p i)
    (integrable_opRStar_kernel_of_isGibbsPolySmooth hφ0 hφpi h1 p i)
    (integrable_opRStar_kernel_of_isGibbsPolySmooth hφ0 hφpi h2 p i),
    fun c {_} _ ↦ funext fun ⟨p, i⟩ ↦ opEStar_smul φ lam c _ p i⟩
  have hSit := iter_smooth_same (U := U) (Q := Q) (F := S) fun hk hf ↦
    hf.opSStar (by omega) h3.contDiff_Q
  have hBit := iter_smooth_same (U := U) (Q := Q) (F := B) fun hk hf ↦
    (hf.opBStar h3.contDiff_U).mono (le_min le_rfl hk)
  have hEit := iter_smooth_dec (U := U) (Q := Q) (F := E) fun hk hf ↦
    hf.opEStar hk h3.contDiff_U hφ0 hφpi
  have hρ7 : IsGibbsPolySmooth U Q 7 ρ := isGibbsPolySmooth_boltzmannDensity U Q α 7
  have hbd_gen : ∀ (ι : Type) (s : Finset ι) (c₀ : ι → ℝ) (deg : ι → ℕ)
      (f : ι → RegimeState d m → ℝ), (∀ t ∈ s, IsGibbsPolySmooth U Q 0 (f t)) →
      ∃ M ≥ 0, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
        normL1V (lyapunovQuad a b c) (∑ t ∈ s, (c₀ t * h ^ deg t) • f t) ≤ M := by
    intro ι s c₀ deg f hf
    refine ⟨∑ t ∈ s, |c₀ t| * normL1V (lyapunovQuad a b c) (f t), Finset.sum_nonneg fun t _ ↦
      mul_nonneg (abs_nonneg _) (normL1V_nonneg (lyapunovQuad_nonneg ha hb hdisc) _),
      fun h hh0 hh1 ↦ ?_⟩
    have hle := (normL1V_finset_sum_smul_le h3 ha hb hdisc s (fun t ↦ c₀ t * h ^ deg t) f hf).2.2
    refine hle.trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
    have hp : h ^ deg t ≤ 1 := pow_le_one₀ hh0 hh1
    have hn := normL1V_nonneg (lyapunovQuad_nonneg ha hb hdisc) (f t)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hp) hn
  obtain ⟨B₁, hB₁0, hB₁⟩ := hbd_gen (Fin 4) Finset.univ
    (fun j ↦ tcCoeff j * (1 / 2) ^ j.1) (fun j ↦ j.1) (fun j ↦ E^[4] (S^[j.1] ρ))
    fun j _ ↦ hEit 4 0 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)
  obtain ⟨B₂, hB₂0, hB₂⟩ := hbd_gen (Fin 4 × Fin 4) Finset.univ
    (fun p ↦ tcCoeff p.1 * (1 / 2) ^ p.1.1 * (tcCoeff p.2 * (1 / 2) ^ p.2.1))
    (fun p ↦ p.1.1 + p.2.1) (fun p ↦ B^[4] (E^[p.1.1] (S^[p.2.1] ρ)))
    fun p _ ↦ hBit 4 0 (by omega) (hEit p.1.1 0 7 (by omega) le_rfl (hSit p.2.1 7 le_rfl hρ7))
  obtain ⟨B₃, hB₃0, hB₃⟩ := hbd_gen (Fin 4 × Fin 4 × Fin 4) Finset.univ
    (fun t ↦ tcCoeff t.1 * (tcCoeff t.2.1 * (1 / 2) ^ t.2.1.1 *
      (tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1)))
    (fun t ↦ t.1.1 + t.2.1.1 + t.2.2.1)
    (fun t ↦ E^[4] (B^[t.1.1] (E^[t.2.1.1] (S^[t.2.2.1] ρ))))
    fun t _ ↦ hEit 4 0 (7 - t.2.1.1) (by omega) (by omega)
      (hBit t.1.1 (7 - t.2.1.1) (by omega)
        (hEit t.2.1.1 (7 - t.2.1.1) 7 (by omega) le_rfl (hSit t.2.2.1 7 le_rfl hρ7)))
  obtain ⟨B₄, hB₄0, hB₄⟩ := hbd_gen (Fin 4 × Fin 4 × Fin 4 × Fin 4) Finset.univ
    (fun q ↦ tcCoeff q.1 * (1 / 2) ^ q.1.1 * (tcCoeff q.2.1 * (tcCoeff q.2.2.1 *
      (1 / 2) ^ q.2.2.1.1 * (tcCoeff q.2.2.2 * (1 / 2) ^ q.2.2.2.1))))
    (fun q ↦ q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1)
    (fun q ↦ S^[4] (E^[q.1.1] (B^[q.2.1.1] (E^[q.2.2.1.1] (S^[q.2.2.2.1] ρ)))))
    fun q _ ↦ hSit 4 0 (by omega) (hEit q.1.1 0 (7 - q.2.2.1.1) (by omega) (by omega)
      (hBit q.2.1.1 (7 - q.2.2.1.1) (by omega)
        (hEit q.2.2.1.1 (7 - q.2.2.1.1) 7 (by omega) le_rfl (hSit q.2.2.2.1 7 le_rfl hρ7))))
  refine ⟨B₁, B₂, B₃, B₄, hB₁0, hB₂0, hB₃0, hB₄0, fun h hh0 hh1 ↦ ?_⟩
  intro η₁ η₂ η₃ η₄
  have hη₁ : η₁ = ∑ j : Fin 4, (tcCoeff j * (1 / 2) ^ j.1 * h ^ j.1) • S^[j.1] ρ := by
    rw [show η₁ = taylorOp3 S (h / 2) ρ from rfl, taylorOp3_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; simp only [div_eq_mul_inv, mul_pow]; ring
  have hη₂ : η₂ = ∑ p : Fin 4 × Fin 4,
      (tcCoeff p.1 * (1 / 2) ^ p.1.1 * (tcCoeff p.2 * (1 / 2) ^ p.2.1) *
        h ^ (p.1.1 + p.2.1)) • E^[p.1.1] (S^[p.2.1] ρ) := by
    rw [show η₂ = taylorOp3 E (h / 2) η₁ from rfl, taylorOp3_eq_sum, hη₁]
    have hst (l : Fin 4) :
        E^[l.1] (∑ j : Fin 4, (tcCoeff j * (1 / 2) ^ j.1 * h ^ j.1) • S^[j.1] ρ) =
        ∑ j : Fin 4, (tcCoeff j * (1 / 2) ^ j.1 * h ^ j.1) • E^[l.1] (S^[j.1] ρ) :=
      hE.iter_sum_smul hP l.1 Finset.univ _ _ fun k hk j _ ↦
        hEit k 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)
    simp_rw [hst, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by
      congr 1; simp only [div_eq_mul_inv, mul_pow, pow_add]; ring
  have hη₃ : η₃ = ∑ t : Fin 4 × Fin 4 × Fin 4,
      (tcCoeff t.1 * (tcCoeff t.2.1 * (1 / 2) ^ t.2.1.1 *
        (tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1)) *
        h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) • B^[t.1.1] (E^[t.2.1.1] (S^[t.2.2.1] ρ)) := by
    rw [show η₃ = taylorOp3 B h η₂ from rfl, taylorOp3_eq_sum, hη₂]
    have hst (l : Fin 4) :
        B^[l.1] (∑ p : Fin 4 × Fin 4, (tcCoeff p.1 * (1 / 2) ^ p.1.1 *
          (tcCoeff p.2 * (1 / 2) ^ p.2.1) * h ^ (p.1.1 + p.2.1)) • E^[p.1.1] (S^[p.2.1] ρ)) =
        ∑ p : Fin 4 × Fin 4, (tcCoeff p.1 * (1 / 2) ^ p.1.1 *
          (tcCoeff p.2 * (1 / 2) ^ p.2.1) * h ^ (p.1.1 + p.2.1)) •
          B^[l.1] (E^[p.1.1] (S^[p.2.1] ρ)) :=
      hB.iter_sum_smul hP l.1 Finset.univ _ _ fun k hk p _ ↦
        hBit k 1 (by omega) (hEit p.1.1 1 7 (by omega) le_rfl (hSit p.2.1 7 le_rfl hρ7))
    simp_rw [hst, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun t _ ↦ by congr 1; simp only [pow_add]; ring
  have hη₄ : η₄ = ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      (tcCoeff q.1 * (1 / 2) ^ q.1.1 * (tcCoeff q.2.1 * (tcCoeff q.2.2.1 *
        (1 / 2) ^ q.2.2.1.1 * (tcCoeff q.2.2.2 * (1 / 2) ^ q.2.2.2.1))) *
        h ^ (q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1)) •
      E^[q.1.1] (B^[q.2.1.1] (E^[q.2.2.1.1] (S^[q.2.2.2.1] ρ))) := by
    rw [show η₄ = taylorOp3 E (h / 2) η₃ from rfl, taylorOp3_eq_sum, hη₃]
    have hst (l : Fin 4) :
        E^[l.1] (∑ t : Fin 4 × Fin 4 × Fin 4, (tcCoeff t.1 * (tcCoeff t.2.1 * (1 / 2) ^ t.2.1.1 *
          (tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1)) * h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) •
          B^[t.1.1] (E^[t.2.1.1] (S^[t.2.2.1] ρ))) =
        ∑ t : Fin 4 × Fin 4 × Fin 4, (tcCoeff t.1 * (tcCoeff t.2.1 * (1 / 2) ^ t.2.1.1 *
          (tcCoeff t.2.2 * (1 / 2) ^ t.2.2.1)) * h ^ (t.1.1 + t.2.1.1 + t.2.2.1)) •
          E^[l.1] (B^[t.1.1] (E^[t.2.1.1] (S^[t.2.2.1] ρ))) :=
      hE.iter_sum_smul hP l.1 Finset.univ _ _ fun k hk t _ ↦
        hEit k 1 (7 - t.2.1.1) (by omega) (by omega) (hBit t.1.1 (7 - t.2.1.1) (by omega)
          (hEit t.2.1.1 (7 - t.2.1.1) 7 (by omega) le_rfl (hSit t.2.2.1 7 le_rfl hρ7)))
    simp_rw [hst, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun q _ ↦ by
      congr 1; simp only [div_eq_mul_inv, mul_pow, pow_add]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (opEStar φ lam)^[4] η₁ = E^[4] η₁ from rfl, hη₁,
      hE.iter_sum_smul hP 4 Finset.univ _ _ fun k hk j _ ↦
        hEit k 1 7 (by omega) le_rfl (hSit j.1 7 le_rfl hρ7)]
    exact hB₁ h hh0 hh1
  · rw [show (opBStar U)^[4] η₂ = B^[4] η₂ from rfl, hη₂,
      hB.iter_sum_smul hP 4 Finset.univ _ _ fun k hk p _ ↦
        hBit k 1 (by omega) (hEit p.1.1 1 7 (by omega) le_rfl (hSit p.2.1 7 le_rfl hρ7))]
    exact hB₂ h hh0 hh1
  · rw [show (opEStar φ lam)^[4] η₃ = E^[4] η₃ from rfl, hη₃,
      hE.iter_sum_smul hP 4 Finset.univ _ _ fun k hk t _ ↦
        hEit k 1 (7 - t.2.1.1) (by omega) (by omega) (hBit t.1.1 (7 - t.2.1.1) (by omega)
          (hEit t.2.1.1 (7 - t.2.1.1) 7 (by omega) le_rfl (hSit t.2.2.1 7 le_rfl hρ7)))]
    exact hB₃ h hh0 hh1
  · rw [show (opSStar Q)^[4] η₄ = S^[4] η₄ from rfl, hη₄,
      hS.iter_sum_smul hP 4 Finset.univ _ _ fun k hk q _ ↦
        hSit k 1 (by omega) (hEit q.1.1 1 (7 - q.2.2.1.1) (by omega) (by omega)
          (hBit q.2.1.1 (7 - q.2.2.1.1) (by omega)
            (hEit q.2.2.1.1 (7 - q.2.2.1.1) 7 (by omega) le_rfl (hSit q.2.2.2.1 7 le_rfl hρ7))))]
    exact hB₄ h hh0 hh1

end SebesTaylor

end Papers.arxiv_2606_13234
