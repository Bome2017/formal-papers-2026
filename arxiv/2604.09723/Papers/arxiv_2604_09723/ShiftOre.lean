module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.RingTheory.DifferenceRing.Simple

/-!
# Shift Ore Algebra `ℚ[n]⟨S⟩` and Polynomial Matrix Coboundary Equivalence

This module formalizes Section 2.2 of
Alex Shvets, *Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for
Conservative Matrix Fields* (`arXiv:2604.09723`):

1. **Polynomial unit-shift automorphism and shift Ore algebra**: `polyShiftAlgEquiv`,
   `RatShiftOre`, `ratShiftS`, `ratShiftC`, `ratShiftAut`, Ore commutation `ratShiftS_mul_C`,
   and operator intertwining `ratShiftAut_mul_S`.
2. **Sequence representation**: `ratShiftActionHom`, `ratShiftAction`, and the forward-difference
   summation identity `ratShiftAction_S_sub_one_partialSum`.
3. **Polynomial matrix coboundary equivalence**:
   `IsPolyCoboundaryEquiv`, reflexivity, and non-degenerate $2 \times 2$ witness
   `exists_nontrivial_isPolyCoboundaryEquiv`.

## Main declarations

- `polyShiftAlgEquiv`, `RatShiftOre`, `ratShiftS`, `ratShiftC`, `ratShiftAut`,
  `ratShiftS_mul_C`, `ratShiftAut_mul_S`.
- `ratShiftAction`, `ratShiftAction_S_sub_one_partialSum`.
- `IsPolyCoboundaryEquiv`, `IsPolyCoboundaryEquiv.refl`, `exists_nontrivial_isPolyCoboundaryEquiv`.

## Source correspondence

- `\label{eq:coboundary-poly}` (§2.2): `RatShiftOre`, `ratShiftS`, `ratShiftC`, `ratShiftAut`,
  `ratShiftS_mul_C`, `ratShiftAut_mul_S`, `ratShiftAction`, `IsPolyCoboundaryEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial

section RatShiftOre

/-- The polynomial unit-shift automorphism $p(X) \mapsto p(X + 1)$ bundled as `R[X] ≃ₐ[R] R[X]`. -/
def polyShiftAlgEquiv (R : Type*) [CommRing R] : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofRingEquiv (f := Polynomial.shiftEquiv R) fun r ↦ Polynomial.shiftEquiv_C R r
/-- Definitional expansion of `polyShiftAlgEquiv`. -/
theorem polyShiftAlgEquiv_def (R : Type*) [CommRing R] (p : R[X]) :
    polyShiftAlgEquiv R p = Polynomial.shiftEquiv R p := rfl
@[simp, grind =] theorem polyShiftAlgEquiv_apply (R : Type*) [CommRing R] (p : R[X]) :
    polyShiftAlgEquiv R p = Polynomial.shiftEquiv R p := rfl
@[simp, grind =] theorem polyShiftAlgEquiv_symm_apply (R : Type*) [CommRing R] (p : R[X]) :
    (polyShiftAlgEquiv R).symm p = (Polynomial.shiftEquiv R).symm p := rfl

/-- The shift Ore algebra $\mathbb{Q}[n]\langle S \rangle$, realized as the skew polynomial
extension `TauCeti.OreExtension (polyShiftAlgEquiv ℚ).toAlgHom 0`. -/
abbrev RatShiftOre : Type := TauCeti.OreExtension (polyShiftAlgEquiv ℚ).toAlgHom 0

/-- The forward shift generator $S \in \mathbb{Q}[n]\langle S \rangle$. -/
def ratShiftS : RatShiftOre := TauCeti.OreExtension.X
/-- Definitional expansion of `ratShiftS`. -/
theorem ratShiftS_def : ratShiftS = (TauCeti.OreExtension.X : RatShiftOre) := rfl

/-- Embedding of polynomial coefficients $p(n) \in \mathbb{Q}[n]$ into
$\mathbb{Q}[n]\langle S \rangle$. -/
def ratShiftC (p : ℚ[X]) : RatShiftOre := TauCeti.OreExtension.C p
/-- Definitional expansion of `ratShiftC`. -/
theorem ratShiftC_def (p : ℚ[X]) : ratShiftC p = (TauCeti.OreExtension.C p : RatShiftOre) := rfl

/-- The $\mathbb{Q}$-algebra automorphism $\sigma$ of $\mathbb{Q}[n]\langle S \rangle$ shifting
polynomial coefficients by $n \mapsto n + 1$ and fixing $S$. -/
def ratShiftAut : RatShiftOre ≃ₐ[ℚ] RatShiftOre :=
  TauCeti.OreExtension.mapAlgEquiv (polyShiftAlgEquiv ℚ) (fun _ ↦ by simp) (fun _ ↦ by simp)
/-- Definitional expansion of `ratShiftAut`. -/
theorem ratShiftAut_def :
    ratShiftAut = TauCeti.OreExtension.mapAlgEquiv (polyShiftAlgEquiv ℚ)
      (fun _ ↦ by simp) (fun _ ↦ by simp) := rfl

@[simp, grind =] theorem ratShiftC_zero : ratShiftC 0 = 0 := by rw [ratShiftC_def, map_zero]
@[simp, grind =] theorem ratShiftC_one : ratShiftC 1 = 1 := by
  rw [ratShiftC_def, TauCeti.OreExtension.C_one]
@[simp, grind =] theorem ratShiftC_add (p q : ℚ[X]) :
    ratShiftC (p + q) = ratShiftC p + ratShiftC q := by
  rw [ratShiftC_def, ratShiftC_def, ratShiftC_def, map_add]
@[simp, grind =] theorem ratShiftC_sub (p q : ℚ[X]) :
    ratShiftC (p - q) = ratShiftC p - ratShiftC q := by
  rw [ratShiftC_def, ratShiftC_def, ratShiftC_def, map_sub]
@[simp, grind =] theorem ratShiftC_neg (p : ℚ[X]) : ratShiftC (-p) = -ratShiftC p := by
  rw [ratShiftC_def, ratShiftC_def, map_neg]
@[simp, grind =] theorem ratShiftC_mul (p q : ℚ[X]) :
    ratShiftC (p * q) = ratShiftC p * ratShiftC q := by
  rw [ratShiftC_def, ratShiftC_def, ratShiftC_def, TauCeti.OreExtension.C_mul]
@[simp, grind =] theorem ratShiftC_smul (c : ℚ) (p : ℚ[X]) :
    ratShiftC (c • p) = c • ratShiftC p := by rw [ratShiftC_def, ratShiftC_def, map_smul]
/-- Injectivity of the polynomial coefficient embedding `ratShiftC`. -/
theorem ratShiftC_injective : Function.Injective ratShiftC := TauCeti.OreExtension.C_injective
@[simp, grind =] theorem ratShiftAut_C (p : ℚ[X]) :
    ratShiftAut (ratShiftC p) = ratShiftC (Polynomial.shiftEquiv ℚ p) := by
  rw [ratShiftAut_def, ratShiftC_def, ratShiftC_def, TauCeti.OreExtension.mapAlgEquiv_C,
    polyShiftAlgEquiv_apply]
@[simp, grind =] theorem ratShiftAut_S : ratShiftAut ratShiftS = ratShiftS := by
  rw [ratShiftAut_def, ratShiftS_def, TauCeti.OreExtension.mapAlgEquiv_X]
@[simp, grind =] theorem ratShiftAut_symm_C (p : ℚ[X]) :
    ratShiftAut.symm (ratShiftC p) = ratShiftC ((Polynomial.shiftEquiv ℚ).symm p) := by
  rw [ratShiftAut_def, ratShiftC_def, ratShiftC_def, TauCeti.OreExtension.mapAlgEquiv_symm_C,
    polyShiftAlgEquiv_symm_apply]
@[simp, grind =] theorem ratShiftAut_symm_S : ratShiftAut.symm ratShiftS = ratShiftS := by
  rw [ratShiftAut_def, ratShiftS_def, TauCeti.OreExtension.mapAlgEquiv_symm_X]
/-- Defining Ore commutation relation $S \, p(n) = p(n + 1) \, S$. -/
theorem ratShiftS_mul_C (p : ℚ[X]) :
    ratShiftS * ratShiftC p = ratShiftC (Polynomial.shiftEquiv ℚ p) * ratShiftS := by
  rw [ratShiftS_def, ratShiftC_def, ratShiftC_def, TauCeti.OreExtension.X_mul_C_zero]; rfl
/-- Iterated Ore commutation $S^k \, p(n) = \sigma^k(p)(n) \, S^k$. -/
theorem ratShiftS_pow_mul_C (k : ℕ) (p : ℚ[X]) :
    ratShiftS ^ k * ratShiftC p = ratShiftC ((Polynomial.shiftEquiv ℚ)^[k] p) * ratShiftS ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, ratShiftS_mul_C, mul_assoc,
      ← pow_succ', Function.iterate_succ_apply']
/-- Operator intertwining identity $\sigma(L) \, S = S \, L$ in $\mathbb{Q}[n]\langle S\rangle$. -/
theorem ratShiftAut_mul_S (L : RatShiftOre) : ratShiftAut L * ratShiftS = ratShiftS * L := by
  induction L using TauCeti.OreExtension.induction_on_mul with
  | C p =>
    change ratShiftAut (ratShiftC p) * ratShiftS = ratShiftS * ratShiftC p
    rw [ratShiftAut_C, ratShiftS_mul_C]
  | X => change ratShiftAut ratShiftS * ratShiftS = ratShiftS * ratShiftS; rw [ratShiftAut_S]
  | add L₁ L₂ ih₁ ih₂ => rw [map_add, add_mul, ih₁, ih₂, mul_add]
  | mul L₁ L₂ ih₁ ih₂ => rw [map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
@[simp, grind =] theorem coeff_ratShiftC (p : ℚ[X]) (k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftC p) k = if k = 0 then p else 0 := by
  rw [ratShiftC_def, TauCeti.OreExtension.coeff_C]
@[simp, grind =] theorem coeff_ratShiftS (k : ℕ) :
    TauCeti.OreExtension.coeff ratShiftS k = if k = 1 then 1 else 0 := by
  rw [ratShiftS_def, TauCeti.OreExtension.coeff_X]
@[simp, grind =] theorem coeff_ratShiftS_pow (m k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftS ^ m) k = if k = m then 1 else 0 := by
  rw [ratShiftS_def, TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
  simp [eq_comm]
@[simp, grind =] theorem coeff_ratShiftC_mul_S (p : ℚ[X]) (k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftC p * ratShiftS) k = if k = 1 then p else 0 := by
  rw [ratShiftC_def, ratShiftS_def, TauCeti.OreExtension.coeff_C_mul, TauCeti.OreExtension.coeff_X]
  split_ifs <;> simp
@[simp, grind =] theorem coeff_ratShiftC_mul_S_pow (p : ℚ[X]) (m k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftC p * ratShiftS ^ m) k = if k = m then p else 0 := by
  rw [ratShiftC_def, ratShiftS_def, TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
    TauCeti.OreExtension.coeff_monomial]; simp [eq_comm]
@[simp, grind =] theorem coeff_ratShiftAut (L : RatShiftOre) (k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftAut L) k =
      Polynomial.shiftEquiv ℚ (TauCeti.OreExtension.coeff L k) := by
  rw [ratShiftAut_def, TauCeti.OreExtension.coeff_mapAlgEquiv, polyShiftAlgEquiv_apply]
@[simp, grind =] theorem coeff_ratShiftAut_symm (L : RatShiftOre) (k : ℕ) :
    TauCeti.OreExtension.coeff (ratShiftAut.symm L) k =
      (Polynomial.shiftEquiv ℚ).symm (TauCeti.OreExtension.coeff L k) := by
  rw [ratShiftAut_def, TauCeti.OreExtension.coeff_mapAlgEquiv_symm, polyShiftAlgEquiv_symm_apply]
/-- Extensionality for operators in `RatShiftOre` by their left $S^k$-coefficients. -/
theorem ratShiftOre_ext {L₁ L₂ : RatShiftOre}
    (h : ∀ k : ℕ, TauCeti.OreExtension.coeff L₁ k = TauCeti.OreExtension.coeff L₂ k) :
    L₁ = L₂ := TauCeti.OreExtension.ext h

/-! #### Action of `RatShiftOre` on sequences `ℕ → K` -/

section SequenceAction
variable {K : Type*} [CommRing K] [Algebra ℚ K]

private def seqIndexMulEnd : Module.End ℚ (ℕ → K) where
  toFun c n := (n : K) * c n
  map_add' c₁ c₂ := by ext n; simp [mul_add]
  map_smul' q c := by ext n; simp [Algebra.smul_def, mul_left_comm]
private def seqForwardShiftEnd : Module.End ℚ (ℕ → K) where
  toFun c n := c (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma aeval_seqIndexMulEnd_apply (p : ℚ[X]) (c : ℕ → K) (n : ℕ) :
    Polynomial.aeval (seqIndexMulEnd (K := K)) p c n = Polynomial.aeval (n : K) p * c n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq, add_mul]
  | monomial k a =>
    have hpow : ∀ m : ℕ, ((seqIndexMulEnd (K := K)) ^ m) c n = (n : K) ^ m * c n := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        change (n : K) * ((seqIndexMulEnd (K := K)) ^ m) c n = (n : K) ^ (m + 1) * c n
        rw [ihm]; ring
    simp [Polynomial.aeval_monomial, Algebra.smul_def, hpow, mul_assoc]
private lemma aeval_shiftEquiv_natCast (p : ℚ[X]) (n : ℕ) :
    Polynomial.aeval (n : K) (Polynomial.shiftEquiv ℚ p) =
      Polynomial.aeval ((n + 1 : ℕ) : K) p := by
  have hcomp :
      ((Polynomial.aeval (n : K) : ℚ[X] →ₐ[ℚ] K).comp (polyShiftAlgEquiv ℚ).toAlgHom) =
        Polynomial.aeval ((n + 1 : ℕ) : K) := by ext; simp [Polynomial.shiftEquiv_X]
  exact AlgHom.congr_fun hcomp p

/-- Universal $\mathbb{Q}$-algebra representation $\mathbb{Q}[n]\langle S\rangle \to
\mathrm{End}_{\mathbb{Q}}(\mathbb{N} \to K)$ sending $p(n)$ to pointwise multiplication by $p(n)$
and $S$ to the forward shift $c_n \mapsto c_{n + 1}$. -/
@[no_expose] def ratShiftActionHom : RatShiftOre →ₐ[ℚ] Module.End ℚ (ℕ → K) :=
  TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (seqIndexMulEnd (K := K)))
    (seqForwardShiftEnd (K := K)) fun p ↦ by
      ext c n
      rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp]
      change Polynomial.aeval (seqIndexMulEnd (K := K)) p c (n + 1) =
        Polynomial.aeval (seqIndexMulEnd (K := K)) (Polynomial.shiftEquiv ℚ p)
          (seqForwardShiftEnd c) n + Polynomial.aeval (seqIndexMulEnd (K := K)) (0 : ℚ[X]) c n
      rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, add_zero, aeval_seqIndexMulEnd_apply,
        aeval_seqIndexMulEnd_apply, aeval_shiftEquiv_natCast]; rfl

/-- Action of a shift operator $L \in \mathbb{Q}[n]\langle S\rangle$ on $c : \mathbb{N} \to K$. -/
def ratShiftAction (L : RatShiftOre) (c : ℕ → K) : ℕ → K := ratShiftActionHom L c
/-- Definitional expansion of `ratShiftAction`. -/
theorem ratShiftAction_def (L : RatShiftOre) (c : ℕ → K) :
    ratShiftAction L c = ratShiftActionHom L c := rfl
@[simp, grind =] theorem ratShiftAction_zero (c : ℕ → K) : ratShiftAction 0 c = 0 := by
  rw [ratShiftAction_def, map_zero, LinearMap.zero_apply]
@[simp, grind =] theorem ratShiftAction_one (c : ℕ → K) : ratShiftAction 1 c = c := by
  rw [ratShiftAction_def, map_one]; rfl
theorem ratShiftAction_add (L₁ L₂ : RatShiftOre) (c : ℕ → K) :
    ratShiftAction (L₁ + L₂) c = ratShiftAction L₁ c + ratShiftAction L₂ c := by
  rw [ratShiftAction_def, map_add, LinearMap.add_apply, ← ratShiftAction_def, ← ratShiftAction_def]
theorem ratShiftAction_sub (L₁ L₂ : RatShiftOre) (c : ℕ → K) :
    ratShiftAction (L₁ - L₂) c = ratShiftAction L₁ c - ratShiftAction L₂ c := by
  rw [ratShiftAction_def, map_sub, LinearMap.sub_apply, ← ratShiftAction_def, ← ratShiftAction_def]
theorem ratShiftAction_neg (L : RatShiftOre) (c : ℕ → K) :
    ratShiftAction (-L) c = -ratShiftAction L c := by
  rw [ratShiftAction_def, map_neg, LinearMap.neg_apply, ← ratShiftAction_def]
theorem ratShiftAction_mul (L₁ L₂ : RatShiftOre) (c : ℕ → K) :
    ratShiftAction (L₁ * L₂) c = ratShiftAction L₁ (ratShiftAction L₂ c) := by
  rw [ratShiftAction_def, map_mul, mul_apply_eq_comp, ← ratShiftAction_def, ← ratShiftAction_def]
@[simp, grind =] theorem ratShiftAction_seq_zero (L : RatShiftOre) :
    ratShiftAction L (0 : ℕ → K) = 0 := by rw [ratShiftAction_def, map_zero]
theorem ratShiftAction_seq_add (L : RatShiftOre) (c₁ c₂ : ℕ → K) :
    ratShiftAction L (c₁ + c₂) = ratShiftAction L c₁ + ratShiftAction L c₂ := by
  rw [ratShiftAction_def, map_add, ← ratShiftAction_def, ← ratShiftAction_def]
theorem ratShiftAction_seq_sub (L : RatShiftOre) (c₁ c₂ : ℕ → K) :
    ratShiftAction L (c₁ - c₂) = ratShiftAction L c₁ - ratShiftAction L c₂ := by
  rw [ratShiftAction_def, map_sub, ← ratShiftAction_def, ← ratShiftAction_def]
theorem ratShiftAction_seq_smul (L : RatShiftOre) (q : ℚ) (c : ℕ → K) :
    ratShiftAction L (q • c) = q • ratShiftAction L c := by
  rw [ratShiftAction_def, map_smul, ← ratShiftAction_def]
@[simp, grind =] theorem ratShiftAction_C (p : ℚ[X]) (c : ℕ → K) (n : ℕ) :
    ratShiftAction (ratShiftC p) c n = Polynomial.aeval (n : K) p * c n := by
  rw [ratShiftAction_def, ratShiftActionHom, ratShiftC_def, TauCeti.OreExtension.liftAlgHom_C,
    aeval_seqIndexMulEnd_apply]
@[simp, grind =] theorem ratShiftAction_S (c : ℕ → K) (n : ℕ) :
    ratShiftAction ratShiftS c n = c (n + 1) := by
  rw [ratShiftAction_def, ratShiftActionHom, ratShiftS_def, TauCeti.OreExtension.liftAlgHom_X]; rfl
@[simp, grind =] theorem ratShiftAction_S_pow (k : ℕ) (c : ℕ → K) (n : ℕ) :
    ratShiftAction (ratShiftS ^ k) c n = c (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ratShiftAction_mul, ratShiftAction_S, ih, Nat.add_right_comm, Nat.add_assoc]

/-- Forward difference identity $(S - 1) \left(\sum_{k = 0}^n c_k\right) = c_{n + 1}$ in
`ratShiftAction`. -/
theorem ratShiftAction_S_sub_one_partialSum (c : ℕ → K) :
    ratShiftAction (ratShiftS - 1) (fun n ↦ ∑ k ∈ range (n + 1), c k) =
      ratShiftAction ratShiftS c := by
  ext n
  rw [ratShiftAction_sub, ratShiftAction_S, ratShiftAction_one]
  simp [Finset.sum_range_succ]
end SequenceAction

/-! #### Polynomial matrix coboundary equivalence -/

/-- Two polynomial matrix recurrences $A(n), B(n) \in \mathrm{Mat}_{r \times r}(\mathbb{Q}[X])$ are
**coboundary equivalent** if there exist a polynomial matrix $U(n)$ and nonzero polynomials
$p_A(n), p_B(n) \in \mathbb{Q}[X]$ such that $p_A(n) A(n) U(n + 1) = p_B(n) U(n) B(n)$. -/
def IsPolyCoboundaryEquiv {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ[X]) : Prop :=
  ∃ (U : Matrix (Fin r) (Fin r) ℚ[X]) (pA pB : ℚ[X]),
    pA ≠ 0 ∧ pB ≠ 0 ∧
      pA • (A * U.map (Polynomial.shiftEquiv (R := ℚ)).toRingHom) = pB • (U * B)
/-- Definitional expansion of `IsPolyCoboundaryEquiv`. -/
theorem isPolyCoboundaryEquiv_def {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ[X]) :
    IsPolyCoboundaryEquiv A B =
      (∃ (U : Matrix (Fin r) (Fin r) ℚ[X]) (pA pB : ℚ[X]),
        pA ≠ 0 ∧ pB ≠ 0 ∧
          pA • (A * U.map (Polynomial.shiftEquiv (R := ℚ)).toRingHom) = pB • (U * B)) := rfl
@[simp, grind =] theorem isPolyCoboundaryEquiv_iff {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℚ[X]} :
    IsPolyCoboundaryEquiv A B ↔
      ∃ (U : Matrix (Fin r) (Fin r) ℚ[X]) (pA pB : ℚ[X]),
        pA ≠ 0 ∧ pB ≠ 0 ∧
          pA • (A * U.map (Polynomial.shiftEquiv (R := ℚ)).toRingHom) = pB • (U * B) := Iff.rfl

/-- Reflexivity of polynomial matrix coboundary equivalence via $U = I_r$ and $p_A = p_B = 1$. -/
theorem IsPolyCoboundaryEquiv.refl {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ[X]) :
    IsPolyCoboundaryEquiv A A := by
  refine ⟨1, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
  have hmap : (1 : Matrix (Fin r) (Fin r) ℚ[X]).map (Polynomial.shiftEquiv ℚ).toRingHom = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmap, mul_one, one_mul]

/-- Non-degenerate $2 \times 2$ witness of distinct polynomial matrices related by an invertible
polynomial coboundary matrix $U(n)$ with $\det U(n) = n + 1 \ne 0$. -/
theorem exists_nontrivial_isPolyCoboundaryEquiv :
    ∃ A B U : Matrix (Fin 2) (Fin 2) ℚ[X],
      A ≠ B ∧ U.det ≠ 0 ∧
        (1 : ℚ[X]) • (A * U.map (Polynomial.shiftEquiv (R := ℚ)).toRingHom) =
          (Polynomial.X + 2 : ℚ[X]) • (U * B) ∧
        IsPolyCoboundaryEquiv A B := by
  let A : Matrix (Fin 2) (Fin 2) ℚ[X] :=
    Matrix.of ![![Polynomial.X + 1, 1], ![0, Polynomial.X + 2]]
  let B : Matrix (Fin 2) (Fin 2) ℚ[X] := 1
  let U : Matrix (Fin 2) (Fin 2) ℚ[X] := Matrix.of ![![Polynomial.X + 1, 1], ![0, 1]]
  have hX2 : (Polynomial.X + 2 : ℚ[X]) ≠ 0 := fun h ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h; norm_num at hev
  have hX1 : (Polynomial.X + 1 : ℚ[X]) ≠ 0 := fun h ↦ by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h; norm_num at hev
  have hrel : (1 : ℚ[X]) • (A * U.map (Polynomial.shiftEquiv (R := ℚ)).toRingHom) =
      (Polynomial.X + 2 : ℚ[X]) • (U * B) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [A, B, U, Polynomial.shiftEquiv_X, smul_eq_mul] <;> ring
  refine ⟨A, B, U, ?_, ?_, hrel, ⟨U, 1, Polynomial.X + 2, one_ne_zero, hX2, hrel⟩⟩
  · intro hAB; have h01 := congrArg (fun M ↦ M 0 1) hAB; simp [A, B] at h01
  · simpa [U, Matrix.det_fin_two_of] using hX1
end RatShiftOre

end
end Papers.arxiv_2604_09723
