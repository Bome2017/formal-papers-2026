module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ManyBodyFock
public import Papers.arxiv_2601_12165.RootStates

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar and Cylinder Fractional Quantum Hall Wavefunction Expansions

Formalization of Sections 1.2.1 (`eq:kappanorm`, `def:WF`, `cor:planar`, `eq:hb`), 1.2.2
(`def:WFc`, `eq:norm2cyl`, `cor:cyl`), and the corresponding proofs in Section 2
(`subsec:ProofofRoot`) from Severin Schraven and Simone Warzel, *"Fractional Quantum Hall
States: Infinite Matrix Product Representation and its Implications"* (`arXiv:2601.12165v1`).

## Main declarations

- Odd-`q` vanishing: `wCoeff_eq_zero_of_odd_not_strictMono`.
- Planar geometry (`cor:planar`): `planarKappa`, `planarWavefnEval`, `planarGeomWeight`,
  `planarCoeff`, `planarCoeff_rootPart`, `planarWavefn`, `planarPaperEval_planarWavefn`,
  `planarWavefn_eq_sum_sectorPart`, `inner_planarSectorOrbital_planarWavefn`,
  `norm_sq_planarWavefn`, `one_le_norm_sq_planarWavefn`.
- Cylinder geometry (`cor:cyl`): `cylKappa`, `cylWavefnEval`, `cylGeomWeight`, `cylCoeff`,
  `cylCoeff_rootPart`, `cylCoeff_eq_zero_of_not_dom`, `cylCoeff_eq_zero_of_odd_not_strictMono`,
  `cylWavefn`, `cylWavefn_eval_eq`, `cylWavefn_ae_eq`, `cylWavefn_eq_sum_sectorPart`,
  `inner_cylSectorOrbital_cylWavefn`, `norm_sq_cylWavefn`, `one_le_norm_sq_cylWavefn`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Odd-`q` Vanishing and Shared Helpers -/

/-- For odd `q` (fermions), the MPS coefficient `w_b(λ)` vanishes whenever `λ` has repeated
parts (`¬ StrictMono λ`). -/
theorem wCoeff_eq_zero_of_odd_not_strictMono {q N : ℕ} (hq : Odd q) {b lam : OrdPartition N}
    (hnsm : ¬ StrictMono lam) : wCoeff q b lam = 0 := by
  have hex : ∃ i j : Fin N, i < j ∧ lam i = lam j := by
    by_contra! h
    exact hnsm fun i j hij ↦ lt_of_le_of_ne (lam.monotone hij.le) (h i j hij)
  obtain ⟨i, j, hij, heq⟩ := hex
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  have hcomp : (fun r : Fin N ↦ (lam r : ℤ)) ∘ ⇑σ = fun r : Fin N ↦ (lam r : ℤ) := by
    funext r
    dsimp only [Function.comp_apply, σ]
    by_cases hri : r = i
    · rw [hri, Equiv.swap_apply_left, heq]
    · by_cases hrj : r = j
      · rw [hrj, Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hp := wProd_perm q (fun r : Fin N ↦ (lam r : ℤ)) σ
  rw [hcomp, Equiv.Perm.sign_swap hij.ne, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, hq.neg_one_pow] at hp
  have h2 : (2 : ℂ) • wProd q (fun r : Fin N ↦ (lam r : ℤ)) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hp]
    conv_lhs => lhs; rw [← one_smul ℂ (wProd q fun r : Fin N ↦ (lam r : ℤ))]
    rw [← add_smul, add_neg_cancel, zero_smul]
  have hw0 : wProd q (fun r : Fin N ↦ (lam r : ℤ)) = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [wCoeff_eq_transitionPoly hq.pos, hw0, LinearMap.zero_apply, LinearMap.map_zero, map_zero,
    inner_zero_right]

/-- Finiteness of `{ lam : SectorPart q N // lam.1 ⪯ mu }` for any bound `mu : OrdPartition N`. -/
instance instFintypeSectorPartDomLE (q : ℕ) {N : ℕ} (mu : OrdPartition N) :
    Fintype { lam : SectorPart q N // lam.1 ⪯ mu } :=
  Fintype.ofInjective
    (fun lam : { lam : SectorPart q N // lam.1 ⪯ mu } ↦
      (⟨lam.1.1, lam.2⟩ : { lam : OrdPartition N // lam ⪯ mu }))
    (fun _ _ h ↦ Subtype.ext (SectorPart.ext
      (congrArg (fun x : { lam : OrdPartition N // lam ⪯ mu } ↦ x.1) h)))

private lemma inv_sqrt_occFact_mul_factorial {N : ℕ} (lam : OrdPartition N) :
    ((Real.sqrt (lam.occFact : ℝ) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt ((lam.occFact : ℝ) * (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹ =
      (lam.occFact : ℂ)⁻¹ * ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)⁻¹ := by
  have hocc : (0 : ℝ) < lam.occFact := Nat.cast_pos.mpr lam.occFact_pos
  rw [Real.sqrt_mul hocc.le, Complex.ofReal_mul, mul_inv, ← mul_assoc, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hocc.le, Complex.ofReal_natCast]

private lemma neg_one_pow_cancel_left (k : ℕ) (a : ℂ) :
    (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * a) = a := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

private lemma neg_one_pow_inv (k : ℕ) : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
  rw [← inv_pow]
  have h : (-1 : ℂ)⁻¹ = -1 := by norm_num
  rw [h]

private lemma eval_monomialSymm_mul_vandermonde (q N : ℕ) (b : OrdPartition N) (w : Fin N → ℂ) :
    MvPolynomial.eval w (monomialSymm N ℂ b) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (w i - w j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) *
        ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
          (wCoeff q b lam.1 / (lam.1.occFact : ℂ)) *
          ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ * ∏ j : Fin N, w (σ j) ^ lam.1 j := by
  have h := congrArg (MvPolynomial.eval w) (monomialSymm_mul_vandermonde_eq_mps_partitions q N b)
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub,
    MvPolynomial.eval_X, map_sum] at h
  refine h.trans (congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * ·)
    (Finset.sum_congr rfl fun lam _ ↦ ?_))
  rfl

private lemma sum_ordDom_eq_sum_sectorDom {q N : ℕ} {b : OrdPartition N} {V : Type*}
    [AddCommMonoid V] [Module ℂ V] (c : OrdPartition N → ℂ) (v : SectorPart q N → V)
    (vOrd : OrdPartition N → V) (hv : ∀ lam : SectorPart q N, vOrd lam.1 = v lam)
    (hodd : ∀ lam : OrdPartition N, Odd q → ¬ StrictMono lam → vOrd lam = 0) :
    ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b }, c lam.1 • vOrd lam.1 =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b }, c lam.1.1 • v lam.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦ Odd q → StrictMono lam.1)]
  have hzero :
      ∑ lam ∈ Finset.univ.filter
          (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦
            ¬ (Odd q → StrictMono lam.1)),
        c lam.1 • vOrd lam.1 = 0 :=
    Finset.sum_eq_zero fun lam hlam ↦ by
      have hn := (Finset.mem_filter.mp hlam).2
      push Not at hn
      rw [hodd lam.1 hn.1 hn.2, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun lam hlam ↦ ⟨⟨lam.1, (Finset.mem_filter.mp hlam).2⟩, lam.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))
    (fun lam _ ↦ ⟨⟨lam.1.1, lam.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam.1.2⟩, rfl⟩)
    (fun lam hlam ↦ ?_)
  dsimp only; rw [hv ⟨lam.1, (Finset.mem_filter.mp hlam).2⟩]

private lemma inner_sum_smul_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ι → H) (hv : Orthonormal ℂ v)
    (κ : Type*) [Fintype κ] (f : κ → ι) (hf : Function.Injective f) (c : κ → ℂ) (k : κ) :
    ⟪v (f k), ∑ j : κ, c j • v (f j)⟫_ℂ = c k := by
  classical
  rw [inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp hv, hf.eq_iff]

private lemma inner_sum_smul_orthonormal_not_mem {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ι → H) (hv : Orthonormal ℂ v)
    (κ : Type*) [Fintype κ] (f : κ → ι) (c : κ → ℂ) (x : ι) (hx : ∀ j : κ, f j ≠ x) :
    ⟪v x, ∑ j : κ, c j • v (f j)⟫_ℂ = 0 := by
  classical
  rw [inner_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp hv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hx j)), mul_zero]

private lemma norm_sq_sum_smul_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ι → H) (hv : Orthonormal ℂ v)
    (κ : Type*) [Fintype κ] (f : κ → ι) (hf : Function.Injective f) (c : κ → ℂ) :
    ‖∑ j : κ, c j • v (f j)‖ ^ 2 = ∑ j : κ, ‖c j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum]
  have hterm : ∀ j : κ, RCLike.re ⟪∑ i : κ, c i • v (f i), c j • v (f j)⟫_ℂ = ‖c j‖ ^ 2 :=
    fun j ↦ by
      rw [inner_smul_right, ← inner_conj_symm, inner_sum_smul_orthonormal v hv κ f hf c j,
        Complex.mul_conj', ← Complex.ofReal_pow]
      rfl
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-! ### 2. Planar Geometry Wavefunction Expansion (`cor:planar`) -/

section PlanarExpansion

/-- Planar normalization factor `κ_{b,N}` of the Laughlin-type state. -/
def planarKappa (q N : ℕ) (b : OrdPartition N) : ℂ :=
  ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * (Real.sqrt (N.factorial : ℝ) : ℂ) *
    ∏ j : Fin N, (Real.sqrt (((q * j.1 + b j).factorial : ℝ) * Real.pi) : ℂ))⁻¹

/-- Definitional unfolding lemma for `planarKappa`. -/
theorem planarKappa_def (q N : ℕ) (b : OrdPartition N) :
    planarKappa q N b =
      ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * (Real.sqrt (N.factorial : ℝ) : ℂ) *
        ∏ j : Fin N, (Real.sqrt (((q * j.1 + b j).factorial : ℝ) * Real.pi) : ℂ))⁻¹ := by rfl

/-- Pointwise evaluation of the planar model wavefunction `Ψ_{b,N}(z₁, ..., z_N)`. -/
def planarWavefnEval (q N : ℕ) (b : OrdPartition N) (z : Fin N → ℂ) : ℂ :=
  planarKappa q N b * MvPolynomial.eval z (monomialSymm N ℂ b) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ q

/-- Definitional unfolding lemma for `planarWavefnEval`. -/
theorem planarWavefnEval_def (q N : ℕ) (b : OrdPartition N) (z : Fin N → ℂ) :
    planarWavefnEval q N b z =
      planarKappa q N b * MvPolynomial.eval z (monomialSymm N ℂ b) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ q := by rfl

/-- Geometry-dependent planar factor `g_b(λ) = ∏_j √(λ_j! / (q j + b_j)!)`. -/
def planarGeomWeight (q N : ℕ) (b lam : OrdPartition N) : ℝ :=
  ∏ j : Fin N, Real.sqrt (((lam j).factorial : ℝ) / ((q * j.1 + b j).factorial : ℝ))

/-- Definitional unfolding lemma for `planarGeomWeight`. -/
theorem planarGeomWeight_def (q N : ℕ) (b lam : OrdPartition N) :
    planarGeomWeight q N b lam =
      ∏ j : Fin N, Real.sqrt (((lam j).factorial : ℝ) / ((q * j.1 + b j).factorial : ℝ)) := by rfl

/-- On the root partition `λ^{(q)}_N(b)`, `planarGeomWeight` equals `1`. -/
@[simp] theorem planarGeomWeight_rootPart (q N : ℕ) (b : OrdPartition N) :
    planarGeomWeight q N b (rootPart q N b) = 1 := by
  rw [planarGeomWeight_def]
  exact Finset.prod_eq_one fun j _ ↦ by
    have hpos : (0 : ℝ) < ((q * j.1 + b j).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp [rootPart_apply, div_self hpos.ne']

/-- Planar occupation-basis expansion coefficient `h_b(λ) = g_b(λ) w_b(λ) / √(M(λ)!)`. -/
def planarCoeff (q N : ℕ) (b lam : OrdPartition N) : ℂ :=
  (planarGeomWeight q N b lam : ℂ) * wCoeff q b lam / (Real.sqrt (lam.occFact : ℝ) : ℂ)

/-- Definitional unfolding lemma for `planarCoeff`. -/
theorem planarCoeff_def (q N : ℕ) (b lam : OrdPartition N) :
    planarCoeff q N b lam =
      (planarGeomWeight q N b lam : ℂ) * wCoeff q b lam / (Real.sqrt (lam.occFact : ℝ) : ℂ) := by
  rfl

/-- Normalization `h_b(λ^{(q)}_N(b)) = 1` for `q ≥ 1`. -/
@[simp] theorem planarCoeff_rootPart {q N : ℕ} (hq : 1 ≤ q) (b : OrdPartition N) :
    planarCoeff q N b (rootPart q N b) = 1 := by
  rw [planarCoeff_def, planarGeomWeight_rootPart, wCoeff_rootPart,
    (rootPart q N b).occFact_eq_one_of_strictMono (rootPart_strictMono hq b)]
  simp

/-- Planar expansion coefficient `h_b(λ)` vanishes when `¬ (λ ⪯ λ^{(q)}_N(b))`. -/
theorem planarCoeff_eq_zero_of_not_dom (q N : ℕ) {b lam : OrdPartition N}
    (h : ¬ lam ⪯ rootPart q N b) : planarCoeff q N b lam = 0 := by
  simp [planarCoeff_def, wCoeff_eq_zero_of_not_dom q h]

/-- For odd `q` (fermions), `planarCoeff` vanishes if `λ` is not strictly increasing. -/
theorem planarCoeff_eq_zero_of_odd_not_strictMono {q N : ℕ} (hq : Odd q) {b lam : OrdPartition N}
    (h : ¬ StrictMono lam) : planarCoeff q N b lam = 0 := by
  simp [planarCoeff_def, wCoeff_eq_zero_of_odd_not_strictMono hq h]

/-- Planar fractional quantum Hall state `Ψ_{b,N}` in `PlanarSectorSpace q N` via its occupation
expansion over `λ ⪯ λ^{(q)}_N(b)`. -/
def planarWavefn (q N : ℕ) (b : OrdPartition N) : PlanarSectorSpace q N :=
  ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
    planarCoeff q N b lam.1 • planarSectorFromOrd q lam.1

/-- Definitional unfolding lemma for `planarWavefn`. -/
theorem planarWavefn_def (q N : ℕ) (b : OrdPartition N) :
    planarWavefn q N b =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
        planarCoeff q N b lam.1 • planarSectorFromOrd q lam.1 := by rfl

private lemma planarPaperEval_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Complex.MultiBargmannFockSpace 1 N) (z : Fin N → ℂ) :
    planarPaperEval N (∑ i ∈ s, f i) z = ∑ i ∈ s, planarPaperEval N (f i) z := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  induction s using Finset.induction_on with
  | empty => simp [planarPaperEval_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, planarPaperEval_def,
      Complex.MultiBargmannFockSpace.add_apply, mul_add,
      ← planarPaperEval_def N (f a) z, ← planarPaperEval_def N (∑ x ∈ s, f x) z, ih]

private lemma planarPaperEval_smul {N : ℕ} (c : ℂ) (f : Complex.MultiBargmannFockSpace 1 N)
    (z : Fin N → ℂ) : planarPaperEval N (c • f) z = c * planarPaperEval N f z := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [planarPaperEval_def, planarPaperEval_def, Complex.MultiBargmannFockSpace.smul_apply]
  ring

private lemma planar_geom_mul_orbital (q N : ℕ) (b lam : OrdPartition N) (σ : Equiv.Perm (Fin N))
    (z : Fin N → ℂ) :
    (planarGeomWeight q N b lam : ℂ) * ∏ j : Fin N, planarOrbital (lam j) (z (σ j)) =
      (∏ j : Fin N, ((Real.sqrt (((q * j.1 + b j).factorial : ℝ) * Real.pi) : ℝ) : ℂ)⁻¹) *
        ∏ j : Fin N, z (σ j) ^ lam j := by
  rw [planarGeomWeight_def, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [planarOrbital_def]
  have ha : (0 : ℝ) < (lam j).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : (0 : ℝ) < (q * j.1 + b j).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_a : ((Real.sqrt ((lam j).factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hsqrt_d : ((Real.sqrt ((q * j.1 + b j).factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  have hsqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
  rw [Real.sqrt_div ha.le, Complex.ofReal_div, Real.sqrt_mul hpi.le, Complex.ofReal_mul,
    Real.sqrt_mul hd.le, Complex.ofReal_mul]
  field_simp [hsqrt_a, hsqrt_d, hsqrt_pi]

/-- Pointwise evaluation of the planar Fock state `planarWavefn q N b` reproduces the exact
model wavefunction `planarWavefnEval q N b` everywhere on `ℂ^N`. -/
theorem planarPaperEval_planarWavefn (q N : ℕ) (b : OrdPartition N) (z : Fin N → ℂ) :
    planarPaperEval N (planarWavefn q N b : Complex.MultiBargmannFockSpace 1 N) z =
      planarWavefnEval q N b z := by
  have hcoe : (planarWavefn q N b : Complex.MultiBargmannFockSpace 1 N) =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
        planarCoeff q N b lam.1 •
          (planarSectorFromOrd q lam.1 : Complex.MultiBargmannFockSpace 1 N) :=
    by rw [planarWavefn_def]; push_cast; rfl
  rw [hcoe, planarPaperEval_sum]
  have hterm : ∀ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
      planarPaperEval N (planarCoeff q N b lam.1 •
          (planarSectorFromOrd q lam.1 : Complex.MultiBargmannFockSpace 1 N)) z =
        ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
          (∏ j : Fin N, ((Real.sqrt (((q * j.1 + b j).factorial : ℝ) * Real.pi) : ℝ) : ℂ)⁻¹) *
          ((wCoeff q b lam.1 / (lam.1.occFact : ℂ)) *
            ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ * ∏ j : Fin N, z (σ j) ^ lam.1 j) := by
    intro lam
    rw [planarPaperEval_smul, coe_planarSectorFromOrd, planarPaperEval_planarSlaterVec,
      planarCoeff_def, planarSlaterFun_def]
    have hfac : (planarGeomWeight q N b lam.1 : ℂ) * wCoeff q b lam.1 /
          (Real.sqrt (lam.1.occFact : ℝ) : ℂ) *
        (((Real.sqrt ((lam.1.occFact : ℝ) * (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
            ∏ j : Fin N, planarOrbital (lam.1 j) (z (σ j))) =
        (((Real.sqrt (lam.1.occFact : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((lam.1.occFact : ℝ) * (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹) *
        (wCoeff q b lam.1 *
          ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
            ((planarGeomWeight q N b lam.1 : ℂ) *
              ∏ j : Fin N, planarOrbital (lam.1 j) (z (σ j)))) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hfac, inv_sqrt_occFact_mul_factorial]
    simp_rw [planar_geom_mul_orbital,
      mul_left_comm (slaterCoeff q N _) (∏ j : Fin N, _), ← Finset.mul_sum]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hev := eval_monomialSymm_mul_vandermonde q N b z
  have hsum : (∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
      (wCoeff q b lam.1 / (lam.1.occFact : ℂ)) *
        ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ * ∏ j : Fin N, z (σ j) ^ lam.1 j) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) *
        (MvPolynomial.eval z (monomialSymm N ℂ b) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ q) := by
    have h1 := congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * ·) hev
    rw [neg_one_pow_cancel_left] at h1
    exact h1.symm
  rw [hsum, planarWavefnEval_def, planarKappa_def, Finset.prod_inv_distrib]
  simp only [mul_inv]
  rw [neg_one_pow_inv]
  ring

/-- Restriction of `planarWavefn q N b` to the active sector basis `SectorPart q N`. -/
theorem planarWavefn_eq_sum_sectorPart (q N : ℕ) (b : OrdPartition N) :
    planarWavefn q N b =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
        planarCoeff q N b lam.1.1 • planarSectorOrbital q N lam.1 := by
  rw [planarWavefn_def]
  exact sum_ordDom_eq_sum_sectorDom (planarCoeff q N b) (planarSectorOrbital q N)
    (planarSectorFromOrd q) (planarSectorFromOrd_of_sectorPart q N)
    (fun _ hq h ↦ planarSectorFromOrd_eq_zero_of_not_strictMono hq h)

/-- Inner product of `planarWavefn q N b` with any occupation-basis vector `Φ_λ`. -/
theorem inner_planarSectorOrbital_planarWavefn (q N : ℕ) (b : OrdPartition N)
    (lam : SectorPart q N) :
    ⟪planarSectorOrbital q N lam, planarWavefn q N b⟫_ℂ = planarCoeff q N b lam.1 := by
  rw [planarWavefn_eq_sum_sectorPart]
  by_cases hdom : lam.1 ⪯ rootPart q N b
  · exact inner_sum_smul_orthonormal (planarSectorOrbital q N) (orthonormal_planarSectorOrbital q N)
      { mu : SectorPart q N // mu.1 ⪯ rootPart q N b } Subtype.val Subtype.val_injective
      (fun mu ↦ planarCoeff q N b mu.1.1) ⟨lam, hdom⟩
  · rw [planarCoeff_eq_zero_of_not_dom q N hdom, inner_sum]
    refine Finset.sum_eq_zero fun mu _ ↦ ?_
    have hne : lam ≠ mu.1 := fun h ↦ hdom (h ▸ mu.2)
    rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_planarSectorOrbital q N),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- Squared Hilbert-space norm of `planarWavefn q N b` as a sum of squared coefficients. -/
theorem norm_sq_planarWavefn (q N : ℕ) (b : OrdPartition N) :
    ‖planarWavefn q N b‖ ^ 2 =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
        ‖planarCoeff q N b lam.1.1‖ ^ 2 := by
  rw [planarWavefn_eq_sum_sectorPart]
  exact norm_sq_sum_smul_orthonormal (planarSectorOrbital q N) (orthonormal_planarSectorOrbital q N)
    { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } Subtype.val Subtype.val_injective
    (fun lam ↦ planarCoeff q N b lam.1.1)

/-- For `q ≥ 1`, the planar state satisfies `1 ≤ ‖Ψ_{b,N}‖²` since the root coefficient is `1`. -/
theorem one_le_norm_sq_planarWavefn {q N : ℕ} (hq : 1 ≤ q) (b : OrdPartition N) :
    1 ≤ ‖planarWavefn q N b‖ ^ 2 := by
  rw [norm_sq_planarWavefn]
  let r : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } :=
    ⟨⟨rootPart q N b, fun _ ↦ rootPart_strictMono hq b⟩, domLE_refl _⟩
  calc (1 : ℝ) = ‖planarCoeff q N b r.1.1‖ ^ 2 := by simp [r, planarCoeff_rootPart hq]
    _ ≤ ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
          ‖planarCoeff q N b lam.1.1‖ ^ 2 :=
        Finset.single_le_sum (f := fun lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } ↦
          ‖planarCoeff q N b lam.1.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)

end PlanarExpansion

/-! ### 3. Cylinder Geometry Wavefunction Expansion (`cor:cyl`) -/

section CylinderExpansion

/-- Cylinder normalization factor `κ_{b,N}` of the Laughlin-type state. -/
def cylKappa (q : ℕ) (γ : ℝ) (N : ℕ) (b : OrdPartition N) : ℂ :=
  ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * (Real.sqrt (N.factorial : ℝ) : ℂ) *
    (Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℂ) ^ N *
    (Real.exp ((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) : ℂ))⁻¹

/-- Definitional unfolding lemma for `cylKappa`. -/
theorem cylKappa_def (q : ℕ) (γ : ℝ) (N : ℕ) (b : OrdPartition N) :
    cylKappa q γ N b =
      ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * (Real.sqrt (N.factorial : ℝ) : ℂ) *
        (Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℂ) ^ N *
        (Real.exp ((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) : ℂ))⁻¹ := by rfl

/-- Pointwise evaluation of the cylinder model wavefunction `Ψ_{b,N}(z₁, ..., z_N)`. -/
def cylWavefnEval (q : ℕ) (γ : ℝ) (N : ℕ) (b : OrdPartition N) (z : Fin N → ℂ) : ℂ :=
  cylKappa q γ N b *
    MvPolynomial.eval (fun j ↦ Complex.exp ((γ : ℂ) * z j)) (monomialSymm N ℂ b) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      (Complex.exp ((γ : ℂ) * z i) - Complex.exp ((γ : ℂ) * z j)) ^ q

/-- Definitional unfolding lemma for `cylWavefnEval`. -/
theorem cylWavefnEval_def (q : ℕ) (γ : ℝ) (N : ℕ) (b : OrdPartition N) (z : Fin N → ℂ) :
    cylWavefnEval q γ N b z =
      cylKappa q γ N b *
        MvPolynomial.eval (fun j ↦ Complex.exp ((γ : ℂ) * z j)) (monomialSymm N ℂ b) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          (Complex.exp ((γ : ℂ) * z i) - Complex.exp ((γ : ℂ) * z j)) ^ q := by rfl

/-- Cylinder geometric weight `g_b(λ) = exp(-γ² Δ_b(λ) / 2)`. -/
def cylGeomWeight (q : ℕ) (γ : ℝ) {N : ℕ} (b lam : OrdPartition N) : ℝ :=
  Real.exp (-(γ ^ 2 / 2) * (deltaWeight q b lam : ℝ))

/-- Definitional unfolding lemma for `cylGeomWeight`. -/
theorem cylGeomWeight_def (q : ℕ) (γ : ℝ) {N : ℕ} (b lam : OrdPartition N) :
    cylGeomWeight q γ b lam = Real.exp (-(γ ^ 2 / 2) * (deltaWeight q b lam : ℝ)) := by rfl

/-- On the root partition `λ^{(q)}_N(b)`, `cylGeomWeight` equals `1`. -/
@[simp] theorem cylGeomWeight_rootPart (q : ℕ) (γ : ℝ) {N : ℕ} (b : OrdPartition N) :
    cylGeomWeight q γ b (rootPart q N b) = 1 := by
  simp [cylGeomWeight_def]

/-- Cylinder occupation-basis expansion coefficient `h_b(λ) = g_b(λ) w_b(λ) / √(M(λ)!)`. -/
def cylCoeff (q : ℕ) (γ : ℝ) {N : ℕ} (b lam : OrdPartition N) : ℂ :=
  (cylGeomWeight q γ b lam : ℂ) * wCoeff q b lam / (Real.sqrt (lam.occFact : ℝ) : ℂ)

/-- Definitional unfolding lemma for `cylCoeff`. -/
theorem cylCoeff_def (q : ℕ) (γ : ℝ) {N : ℕ} (b lam : OrdPartition N) :
    cylCoeff q γ b lam =
      (cylGeomWeight q γ b lam : ℂ) * wCoeff q b lam / (Real.sqrt (lam.occFact : ℝ) : ℂ) := by rfl

/-- Normalization `h_b(λ^{(q)}_N(b)) = 1` for `q ≥ 1`. -/
@[simp] theorem cylCoeff_rootPart {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) (b : OrdPartition N) :
    cylCoeff q γ b (rootPart q N b) = 1 := by
  rw [cylCoeff_def, cylGeomWeight_rootPart, wCoeff_rootPart,
    (rootPart q N b).occFact_eq_one_of_strictMono (rootPart_strictMono hq b)]
  simp

/-- Cylinder expansion coefficient `h_b(λ)` vanishes when `¬ (λ ⪯ λ^{(q)}_N(b))`. -/
theorem cylCoeff_eq_zero_of_not_dom (q : ℕ) (γ : ℝ) {N : ℕ} {b lam : OrdPartition N}
    (h : ¬ lam ⪯ rootPart q N b) : cylCoeff q γ b lam = 0 := by
  simp [cylCoeff_def, wCoeff_eq_zero_of_not_dom q h]

/-- For odd `q` (fermions), `cylCoeff` vanishes if `λ` is not strictly increasing. -/
theorem cylCoeff_eq_zero_of_odd_not_strictMono {q : ℕ} (hq : Odd q) (γ : ℝ) {N : ℕ}
    {b lam : OrdPartition N} (h : ¬ StrictMono lam) : cylCoeff q γ b lam = 0 := by
  simp [cylCoeff_def, wCoeff_eq_zero_of_odd_not_strictMono hq h]

/-- Cylinder fractional quantum Hall state `Ψ_{b,N}` in `CylSectorSpace q γ N` via its
occupation expansion over `λ ⪯ λ^{(q)}_N(b)`. -/
def cylWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    CylSectorSpace q γ N :=
  ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
    cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1

/-- Definitional unfolding lemma for `cylWavefn`. -/
theorem cylWavefn_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    cylWavefn q γ b =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
        cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1 := by rfl

private lemma cyl_geom_mul_prod_orbital (q : ℕ) (γ : ℝ) [hγ : Fact (0 < γ)] {N : ℕ}
    (b lam : OrdPartition N) (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ) :
    (cylGeomWeight q γ b lam : ℂ) *
        ∏ j : Fin N, (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j)) =
      ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ ^ N *
        (Real.exp ((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) : ℂ)⁻¹ *
        ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j := by
  have hprod :
      (∏ j : Fin N, (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j))) =
        ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ ^ N *
          (Real.exp (-(γ ^ 2 / 2) * ∑ j : Fin N, (lam j : ℝ) ^ 2) : ℂ) *
          ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j := by
    have hsqrt : (Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) : ℂ) =
        ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ := by
      rw [← inv_div, Real.sqrt_inv, Complex.ofReal_inv]
    have hterm : ∀ j : Fin N,
        (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j)) =
          ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ *
            (Real.exp (-(γ ^ 2 / 2) * (lam j : ℝ) ^ 2) : ℂ) *
            Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j := fun j ↦ by
      rw [coe_cylHalfOrbital, cylOrbital_apply, hsqrt]
      have hpow : Complex.exp ((γ : ℂ) * z (σ j) * ((lam j : ℤ) : ℂ)) =
          Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j := by
        rw [Int.cast_natCast, mul_comm ((γ : ℂ) * z (σ j)) (lam j : ℂ), Complex.exp_nat_mul]
      have hexp : -(γ ^ 2 * ((lam j : ℤ) : ℝ) ^ 2) / 2 = -(γ ^ 2 / 2) * (lam j : ℝ) ^ 2 := by
        rw [Int.cast_natCast]; ring
      rw [hpow, hexp]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
  have hexp_mul : (Real.exp (-(γ ^ 2 / 2) * (deltaWeight q b lam : ℝ)) : ℂ) *
      (Real.exp (-(γ ^ 2 / 2) * ∑ j : Fin N, (lam j : ℝ) ^ 2) : ℂ) =
      (Real.exp ((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have hdw : deltaWeight q b lam =
        ∑ j : Fin N, (((rootPart q N b j : ℤ) ^ 2) - (lam j : ℤ) ^ 2) := by rfl
    have hdelta : (deltaWeight q b lam : ℝ) =
        (∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) - ∑ j : Fin N, (lam j : ℝ) ^ 2 := by
      rw [hdw]
      simp only [rootPart_apply, Finset.sum_sub_distrib]
      push_cast; rfl
    rw [hdelta]
    have hexp_sum : -(γ ^ 2 / 2) *
          ((∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) - ∑ j : Fin N, (lam j : ℝ) ^ 2) +
        -(γ ^ 2 / 2) * ∑ j : Fin N, (lam j : ℝ) ^ 2 =
        -((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) := by ring
    rw [hexp_sum, Real.exp_neg, Complex.ofReal_inv]
  rw [hprod, cylGeomWeight_def]
  calc (Real.exp (-(γ ^ 2 / 2) * (deltaWeight q b lam : ℝ)) : ℂ) *
        (((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ ^ N *
          (Real.exp (-(γ ^ 2 / 2) * ∑ j : Fin N, (lam j : ℝ) ^ 2) : ℂ) *
          ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j)
      = ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ ^ N *
          ((Real.exp (-(γ ^ 2 / 2) * (deltaWeight q b lam : ℝ)) : ℂ) *
            (Real.exp (-(γ ^ 2 / 2) * ∑ j : Fin N, (lam j : ℝ) ^ 2) : ℂ)) *
          ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam j := by ring
    _ = _ := by rw [hexp_mul]

/-- Pointwise evaluation identity for the cylinder occupation expansion `cor:cyl`. -/
theorem cylWavefn_eval_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (z : Fin N → ℂ) :
    ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
        cylCoeff q γ b lam.1 * cylSlaterFun q γ lam.1 z =
      cylWavefnEval q γ N b z := by
  have hterm : ∀ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
      cylCoeff q γ b lam.1 * cylSlaterFun q γ lam.1 z =
        ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((2 * Real.pi * Real.sqrt Real.pi) / γ) : ℝ) : ℂ)⁻¹ ^ N *
          (Real.exp ((γ ^ 2 / 2) * ∑ j : Fin N, ((q * j.1 + b j : ℝ) ^ 2)) : ℂ)⁻¹ *
          ((wCoeff q b lam.1 / (lam.1.occFact : ℂ)) *
            ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
              ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam.1 j) := by
    intro lam
    rw [cylCoeff_def, cylSlaterFun_def]
    have hfac : (cylGeomWeight q γ b lam.1 : ℂ) * wCoeff q b lam.1 /
          (Real.sqrt (lam.1.occFact : ℝ) : ℂ) *
        (((Real.sqrt ((lam.1.occFact : ℝ) * (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
            ∏ j : Fin N, (cylHalfOrbital γ (lam.1 j) : CylinderBargmannSpace γ) (z (σ j))) =
        (((Real.sqrt (lam.1.occFact : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((lam.1.occFact : ℝ) * (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹) *
        (wCoeff q b lam.1 *
          ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
            ((cylGeomWeight q γ b lam.1 : ℂ) *
              ∏ j : Fin N,
                (cylHalfOrbital γ (lam.1 j) : CylinderBargmannSpace γ) (z (σ j)))) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hfac, inv_sqrt_occFact_mul_factorial]
    simp_rw [cyl_geom_mul_prod_orbital,
      mul_left_comm (slaterCoeff q N _) (_⁻¹ ^ N * _⁻¹), ← Finset.mul_sum]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hev := eval_monomialSymm_mul_vandermonde q N b fun j ↦ Complex.exp ((γ : ℂ) * z j)
  have hsum : (∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
      (wCoeff q b lam.1 / (lam.1.occFact : ℂ)) *
        ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
          ∏ j : Fin N, Complex.exp ((γ : ℂ) * z (σ j)) ^ lam.1 j) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) *
        (MvPolynomial.eval (fun j ↦ Complex.exp ((γ : ℂ) * z j)) (monomialSymm N ℂ b) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            (Complex.exp ((γ : ℂ) * z i) - Complex.exp ((γ : ℂ) * z j)) ^ q) := by
    have h1 := congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * ·) hev
    rw [neg_one_pow_cancel_left] at h1
    exact h1.symm
  rw [hsum, cylWavefnEval_def, cylKappa_def]
  simp only [mul_inv, inv_pow]
  rw [neg_one_pow_inv]
  ring

private lemma cyl_lp_coeFn_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun p ↦ ∑ i ∈ s, (f i : α → ℂ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with p hp
    rw [Finset.sum_empty, hp, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with p ha' hs'
    rw [ha', Pi.add_apply, hs', Finset.sum_insert ha]

/-- Almost-everywhere agreement of the cylinder Hilbert-space state `cylWavefn q γ b` with
the entire wavefunction `cylWavefnEval q γ N b` on `Fin N → ℝ × ℝ`. -/
theorem cylWavefn_ae_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    ((cylWavefn q γ b : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)) =ᵐ[cylNMeasure γ N]
      fun p ↦ cylWavefnEval q γ N b fun j ↦ (p j).1 + (p j).2 * Complex.I := by
  have hcoe : ((cylWavefn q γ b : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)) =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
        cylCoeff q γ b lam.1 •
          ((cylSectorFromOrd q γ lam.1 : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)) := by
    rw [cylWavefn_def]; push_cast; rfl
  have hterm : ∀ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
      (⇑(cylCoeff q γ b lam.1 •
          ((cylSectorFromOrd q γ lam.1 : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N))) :
          (Fin N → ℝ × ℝ) → ℂ) =ᵐ[cylNMeasure γ N]
        fun p ↦ cylCoeff q γ b lam.1 *
          cylSlaterFun q γ lam.1 fun j ↦ ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I :=
    fun lam ↦ (Lp.coeFn_smul _ _).trans <| by
      rw [coe_cylSectorFromOrd]
      exact (cylSlaterRaw_ae_eq_cylSlaterFun q γ lam.1).mono fun _ h ↦ by
        simp [h, smul_eq_mul]
  rw [hcoe]
  have hsum := cyl_lp_coeFn_sum Finset.univ
    (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦
      cylCoeff q γ b lam.1 •
        ((cylSectorFromOrd q γ lam.1 : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)))
  filter_upwards [hsum, ae_all_iff.2 hterm] with p hp1 hp2
  rw [hp1]
  simp_rw [hp2]
  exact cylWavefn_eval_eq q γ b fun j ↦ ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I

/-- Restriction of `cylWavefn q γ b` to the active sector basis `SectorPart q N`. -/
theorem cylWavefn_eq_sum_sectorPart (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) :
    cylWavefn q γ b =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
        cylCoeff q γ b lam.1.1 • cylSectorOrbital q γ N lam.1 := by
  rw [cylWavefn_def]
  exact sum_ordDom_eq_sum_sectorDom (cylCoeff q γ b) (cylSectorOrbital q γ N)
    (cylSectorFromOrd q γ) (cylSectorFromOrd_of_sectorPart q γ)
    (fun _ hq h ↦ cylSectorFromOrd_eq_zero_of_not_strictMono γ hq h)

/-- Inner product of `cylWavefn q γ b` with any occupation-basis vector `Φ_λ`. -/
theorem inner_cylSectorOrbital_cylWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (lam : SectorPart q N) :
    ⟪cylSectorOrbital q γ N lam, cylWavefn q γ b⟫_ℂ = cylCoeff q γ b lam.1 := by
  rw [cylWavefn_eq_sum_sectorPart]
  by_cases hdom : lam.1 ⪯ rootPart q N b
  · exact inner_sum_smul_orthonormal (cylSectorOrbital q γ N) (orthonormal_cylSectorOrbital q γ N)
      { mu : SectorPart q N // mu.1 ⪯ rootPart q N b } Subtype.val Subtype.val_injective
      (fun mu ↦ cylCoeff q γ b mu.1.1) ⟨lam, hdom⟩
  · rw [cylCoeff_eq_zero_of_not_dom q γ hdom]
    exact inner_sum_smul_orthonormal_not_mem (cylSectorOrbital q γ N)
      (orthonormal_cylSectorOrbital q γ N) { mu : SectorPart q N // mu.1 ⪯ rootPart q N b }
      Subtype.val (fun mu ↦ cylCoeff q γ b mu.1.1) lam (fun mu h ↦ hdom (h ▸ mu.2))

/-- Squared Hilbert-space norm of `cylWavefn q γ b` as a sum of squared coefficients. -/
theorem norm_sq_cylWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    ‖cylWavefn q γ b‖ ^ 2 =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
        ‖cylCoeff q γ b lam.1.1‖ ^ 2 := by
  rw [cylWavefn_eq_sum_sectorPart]
  exact norm_sq_sum_smul_orthonormal (cylSectorOrbital q γ N) (orthonormal_cylSectorOrbital q γ N)
    { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } Subtype.val Subtype.val_injective
    (fun lam ↦ cylCoeff q γ b lam.1.1)

/-- For `q ≥ 1`, the cylinder state satisfies `1 ≤ ‖Ψ_{b,N}‖²` since the root coefficient is `1`. -/
theorem one_le_norm_sq_cylWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) : 1 ≤ ‖cylWavefn q γ b‖ ^ 2 := by
  rw [norm_sq_cylWavefn]
  let r : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } :=
    ⟨⟨rootPart q N b, fun _ ↦ rootPart_strictMono hq b⟩, domLE_refl _⟩
  calc (1 : ℝ) = ‖cylCoeff q γ b r.1.1‖ ^ 2 := by simp [r, cylCoeff_rootPart hq]
    _ ≤ ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b },
          ‖cylCoeff q γ b lam.1.1‖ ^ 2 :=
        Finset.single_le_sum (f := fun lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b } ↦
          ‖cylCoeff q γ b lam.1.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)

end CylinderExpansion

end Papers.arxiv_2601_12165

end
