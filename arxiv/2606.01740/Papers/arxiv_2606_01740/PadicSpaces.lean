module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean
   Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality", arXiv:2606.01740,
   https://arxiv.org/abs/2606.01740v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.AbsoluteValue.Nonarchimedean
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Papers.arxiv_2606_01740.Archimedean
public import Papers.arxiv_2606_01740.Nonarchimedean

/-!
# Real Specialization Bridge, Weighted $2$-Adic Sharpness, and $\ell^\infty$ Witnesses

This module connects the non-Archimedean Clarkson angle and Massera–Schäffer–Pečarić–Rajić
inequalities of K. Mahesh Krishna, *Non-Archimedean Massera-Schaffer-Maligranda-Pecaric-Rajic
Inequality* (`arXiv:2606.01740v1`), to concrete valued subfields of $\mathbb{R}$, finite-dimensional
weighted $2$-adic normed planes, and infinite-dimensional $p$-adic Banach sequence spaces under
standard Lean axioms:

1. **Real specialization bridge**: over $\mathbb{K} = \mathbb{R}$ (`F = ℝ`, or `F = ℚ` on vectors
   with rational norm), `nonarchClarksonAngle` reduces to the classical Archimedean `clarksonAngle`
   $\alpha[x, y] = \|\|x\|^{-1} x - \|y\|^{-1} y\|$.
2. **Valued subfield of $\mathbb{R}$ (`WithAbs (Rat.AbsoluteValue.padic p)`)**: equipping
   $\mathbb{Q}$ with the $p$-adic absolute value via `WithAbs` yields a non-Archimedean valued
   field embedded in
   $\mathbb{R}$ (`[Algebra K ℝ]`) whose valuation differs from the Euclidean absolute value on
   $\mathbb{R}$. On `Fin 2 → WithAbs (Rat.AbsoluteValue.padic 2)`, we instantiate both
   `nonarch_massera_schaffer_subfield` and
   `nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield` on nonzero vectors with
   `‖normScalar K x‖ = 2 ≠ 1 / 2 = ‖x‖`.
3. **Weighted $2$-adic plane (`WeightedPadicPlane`)**: on $\mathbb{Q}_2 \times \mathbb{Q}_2$ with
   ultrametric norm $\|(z_1, z_2)\| = \max\{|z_1|_2, \frac{3}{4} |z_2|_2\}$, the pair
   $x = (2, 0)$ and $y = (2, 1)$ satisfies $\|x\| = 1/2 \ne 3/4 = \|y\|$,
   $|\|x\||_2 = 2 \ne \|x\|$, $|\|y\||_2 = 4 \ne \|y\|$, left one-sided upper bound $3/8$, right
   one-sided upper bound $1/4 < 3/8$, and exact minimum attainment
   $\alpha[x, y] = 1/4 = \min\{3/8, 1/4\}$.
4. **Infinite-dimensional $p$-adic Banach space $\ell^\infty(\mathbb{N}, \mathbb{Q}_p)$**: we equip
   `lp (fun _ : α ↦ ℚ_[p]) ⊤` with `IsUltrametricDist`, prove via discreteness of the $p$-adic norm
   value group that every bounded sequence in $\mathbb{Q}_p$ has rational supremum norm (yielding
   unconditional `nonarch_massera_schaffer_lp_top_padic` and `nonarch_pecaric_rajic_lp_top_padic`),
   prove infinite-dimensionality of `lp (fun _ : ℕ ↦ ℚ_[p]) ⊤`, and exhibit three linearly
   independent vectors in `lp (fun _ : ℕ ↦ ℚ_[2]) ⊤` with pairwise distinct norms $2, 1, 1/2$.

## Main declarations

* `Papers.arxiv_2606_01740.nonarchClarksonAngle_real`,
  `Papers.arxiv_2606_01740.nonarchClarksonAngle_rat_real`: bridges between `nonarchClarksonAngle`
  and `clarksonAngle` over `ℝ`.
* `Papers.arxiv_2606_01740.instIsUltrametricDistWithAbsPadic`,
  `Papers.arxiv_2606_01740.norm_pi_withAbs_padic_mem_range`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_withAbs_padic_pi`,
  `Papers.arxiv_2606_01740.nonarch_pecaric_rajic_withAbs_padic_pi`,
  `Papers.arxiv_2606_01740.exists_withAbs_padic_subfield_witness`: valued-subfield `WithAbs`
  instantiations and concrete `p = 2` non-vacuity witness.
* `Papers.arxiv_2606_01740.WeightedPadicPlane`,
  `Papers.arxiv_2606_01740.WeightedPadicPlane.nonarch_massera_schaffer_weighted`,
  `Papers.arxiv_2606_01740.WeightedPadicPlane.strict_branch_separation_and_min_attainment`:
  weighted $2$-adic normed plane and non-equinorm strict branch separation / attainment witness.
* `Papers.arxiv_2606_01740.instIsUltrametricDistLpTopPadic`,
  `Papers.arxiv_2606_01740.norm_lp_top_padic_mem_range_rat`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_lp_top_padic`,
  `Papers.arxiv_2606_01740.nonarch_pecaric_rajic_lp_top_padic`,
  `Papers.arxiv_2606_01740.not_finiteDimensional_lp_top_padic`,
  `Papers.arxiv_2606_01740.exists_infinite_dim_padic_pecaric_rajic_witness`: ultrametric
  infinite-dimensional $\ell^\infty(\mathbb{N}, \mathbb{Q}_p)$ specializations and witness.

## Source correspondence

Connects Sections 1 and 2 of `MASSERA-SCHAFFER-MALIGRANDA.tex`
(`arXiv:2606.01740v1`):
* Lines 94–97 & 145–148 (Archimedean vs. non-Archimedean Clarkson angle $\alpha[x, y]$):
  `nonarchClarksonAngle_real`, `nonarchClarksonAngle_rat_real`.
* Lines 150–183 (Theorem 2.1, asymmetric bounds `\label{1}`–`\label{2}`, and `\|x\|, \|y\| \in K`
  remark on line 184): `nonarch_massera_schaffer_withAbs_padic_pi`,
  `WeightedPadicPlane.strict_branch_separation_and_min_attainment`,
  `nonarch_massera_schaffer_lp_top_padic`.
* Lines 185–212 (Theorem 2.2): `nonarch_pecaric_rajic_withAbs_padic_pi`,
  `exists_withAbs_padic_subfield_witness`, `nonarch_pecaric_rajic_lp_top_padic`,
  `exists_infinite_dim_padic_pecaric_rajic_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01740

/-! ### 1. Real Specialization Bridge -/

section RealBridge

/-- Over `K = ℝ` with `F = ℝ`, `nonarchClarksonAngle` coincides with the classical Archimedean
Clarkson angle `clarksonAngle`. -/
@[simp, grind =]
theorem nonarchClarksonAngle_real {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) :
    nonarchClarksonAngle ℝ (K := ℝ) x y = clarksonAngle x y := by
  rw [nonarchClarksonAngle_def, normScalar_real, normScalar_real, clarksonAngle_def]

/-- Over `K = ℝ` with `F = ℚ`, `nonarchClarksonAngle` coincides with `clarksonAngle` whenever both
vectors have rational real norms. -/
theorem nonarchClarksonAngle_rat_real {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : ‖x‖ ∈ Set.range (algebraMap ℚ ℝ)) (hy : ‖y‖ ∈ Set.range (algebraMap ℚ ℝ)) :
    nonarchClarksonAngle ℚ (K := ℝ) x y = clarksonAngle x y := by
  rw [← nonarchClarksonAngle_tower (F₁ := ℚ) (F₂ := ℝ) hx hy, nonarchClarksonAngle_real]

/-- Over `K = ℝ` with `F = ℝ`, the normalized finite sum in the multi-vector Clarkson inequality
coincides with the classical radially normalized sum `∑ i ∈ s, ‖x i‖⁻¹ • x i`. -/
theorem sum_inv_normScalar_real_smul {ι X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (x : ι → X) :
    (∑ i ∈ s, (normScalar ℝ (K := ℝ) (x i))⁻¹ • x i) = ∑ i ∈ s, ‖x i‖⁻¹ • x i := by
  simp only [normScalar_real]

end RealBridge

/-! ### 2. Valued Subfield of `ℝ` Instantiation (`WithAbs (Rat.AbsoluteValue.padic p)`) -/

section WithAbsPadicSubfield

/-- Paper-scoped ultrametric distance instance on `WithAbs (Rat.AbsoluteValue.padic p)`, turning
`(ℚ, |·|_p)` into a non-Archimedean normed field equipped with `Algebra _ ℝ`. -/
scoped instance instIsUltrametricDistWithAbsPadic {p : ℕ} [Fact p.Prime] :
    IsUltrametricDist (WithAbs (Rat.AbsoluteValue.padic p)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦
    PaperLib.Rat.AbsoluteValue.isNonarchimedean_padic p x.ofAbs y.ofAbs

/-- Every element of `WithAbs (Rat.AbsoluteValue.padic p)` has real norm belonging to
`Set.range (algebraMap (WithAbs (Rat.AbsoluteValue.padic p)) ℝ)`. -/
theorem norm_withAbs_padic_mem_range {p : ℕ} [Fact p.Prime]
    (x : WithAbs (Rat.AbsoluteValue.padic p)) :
    ‖x‖ ∈ Set.range (algebraMap (WithAbs (Rat.AbsoluteValue.padic p)) ℝ) := by
  refine ⟨WithAbs.toAbs (Rat.AbsoluteValue.padic p) (padicNorm p x.ofAbs), ?_⟩
  rw [WithAbs.algebraMap_left_apply, WithAbs.ofAbs_toAbs, WithAbs.norm_eq_apply_ofAbs,
    Rat.AbsoluteValue.padic_eq_padicNorm]
  rfl

/-- Every vector in the finite-dimensional sup-normed space
`ι → WithAbs (Rat.AbsoluteValue.padic p)` has real norm belonging to
`Set.range (algebraMap (WithAbs (Rat.AbsoluteValue.padic p)) ℝ)`. -/
theorem norm_pi_withAbs_padic_mem_range {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (v : ι → WithAbs (Rat.AbsoluteValue.padic p)) :
    ‖v‖ ∈ Set.range (algebraMap (WithAbs (Rat.AbsoluteValue.padic p)) ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ ‖v j‖₊)
    have hnorm : ‖v‖ = ‖v i‖ := by
      have hsup : ‖v‖₊ = Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ‖v j‖₊) := by
        rw [Pi.nnNorm_def, Finset.sup'_eq_sup]
      exact congrArg NNReal.toReal (hsup.trans hi)
    rw [hnorm]
    exact norm_withAbs_padic_mem_range (v i)

/-- Unconditional non-Archimedean Massera–Schäffer inequality on
`ι → WithAbs (Rat.AbsoluteValue.padic p)` via `nonarch_massera_schaffer_subfield`. -/
theorem nonarch_massera_schaffer_withAbs_padic_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {x y : ι → WithAbs (Rat.AbsoluteValue.padic p)} (hx : x ≠ 0) (hy : y ≠ 0) :
    let K := WithAbs (Rat.AbsoluteValue.padic p)
    nonarchClarksonAngle K (K := K) x y ≤
      min
        ((1 / ‖normScalar K (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar K (K := K) x / normScalar K (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar K (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar K (K := K) y / normScalar K (K := K) x‖ * ‖x‖)) :=
  nonarch_massera_schaffer_subfield hx hy
    (norm_pi_withAbs_padic_mem_range x) (norm_pi_withAbs_padic_mem_range y)

/-- Unconditional non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality on
`ι → WithAbs (Rat.AbsoluteValue.padic p)` via
`nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield`. -/
theorem nonarch_pecaric_rajic_withAbs_padic_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (x : Fin n → ι → WithAbs (Rat.AbsoluteValue.padic p))
    (hx : ∀ j, x j ≠ 0) :
    let K := WithAbs (Rat.AbsoluteValue.padic p)
    ‖∑ j, (normScalar K (K := K) (x j))⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖normScalar K (K := K) (x k)‖) *
          max ‖∑ j, x j‖
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              fun j ↦
                ‖1 - normScalar K (K := K) (x k) / normScalar K (K := K) (x j)‖ * ‖x j‖) :=
  nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield hn x hx
    (fun j ↦ norm_pi_withAbs_padic_mem_range (x j))

private lemma norm_pair_pi {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖(![a, b] : Fin 2 → E)‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).mpr ?_)
    (max_le (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → E) 0)
      (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → E) 1))
  intro i
  fin_cases i
  · exact le_max_left ‖a‖ ‖b‖
  · exact le_max_right ‖a‖ ‖b‖

private lemma padic_two_apply_two : Rat.AbsoluteValue.padic 2 (2 : ℚ) = 1 / 2 := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicNorm.padicNorm_p_of_prime]
  norm_num

/-- Concrete non-vacuity witness for `[Algebra K ℝ]` at `K = WithAbs (Rat.AbsoluteValue.padic 2)` on
`Fin 2 → K`: the vector `x = ![(WithAbs.equiv _).symm 2, 0]` has real norm `‖x‖ = 1 / 2` while its
transported scalar norm has `2`-adic valuation `‖normScalar K x‖ = 2 ≠ ‖x‖`, and both
`nonarch_massera_schaffer_subfield` and `nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield`
hold on `![x, y]` with `y = ![0, 1]`. -/
theorem exists_withAbs_padic_subfield_witness :
    let K := WithAbs (Rat.AbsoluteValue.padic 2)
    ∃ x y : Fin 2 → K,
      x ≠ 0 ∧ y ≠ 0 ∧
      ‖x‖ = 1 / 2 ∧ ‖y‖ = 1 ∧
      ‖x‖ ∈ Set.range (algebraMap K ℝ) ∧ ‖y‖ ∈ Set.range (algebraMap K ℝ) ∧
      ‖normScalar K (K := K) x‖ = 2 ∧
      ‖normScalar K (K := K) x‖ ≠ ‖x‖ ∧
      nonarchClarksonAngle K (K := K) x y ≤
        min
          ((1 / ‖normScalar K (K := K) x‖) *
            max ‖x - y‖ (‖1 - normScalar K (K := K) x / normScalar K (K := K) y‖ * ‖y‖))
          ((1 / ‖normScalar K (K := K) y‖) *
            max ‖x - y‖ (‖1 - normScalar K (K := K) y / normScalar K (K := K) x‖ * ‖x‖)) ∧
      ‖∑ j : Fin 2, (normScalar K (K := K) (![x, y] j))⁻¹ • (![x, y] j)‖ ≤
        Finset.univ.inf' Finset.univ_nonempty fun k ↦
          (1 / ‖normScalar K (K := K) (![x, y] k)‖) *
            max ‖∑ j : Fin 2, ![x, y] j‖
              (Finset.univ.sup' Finset.univ_nonempty fun j ↦
                ‖1 - normScalar K (K := K) (![x, y] k) / normScalar K (K := K) (![x, y] j)‖ *
                  ‖![x, y] j‖) := by
  let K := WithAbs (Rat.AbsoluteValue.padic 2)
  let twoK : K := (WithAbs.equiv (Rat.AbsoluteValue.padic 2)).symm 2
  let x : Fin 2 → K := ![twoK, 0]
  let y : Fin 2 → K := ![0, 1]
  have htwo_norm : ‖twoK‖ = 1 / 2 := by
    change Rat.AbsoluteValue.padic 2 2 = 1 / 2
    exact padic_two_apply_two
  have hx_norm : ‖x‖ = 1 / 2 := by
    rw [norm_pair_pi, htwo_norm, norm_zero]
    norm_num
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_pair_pi, norm_zero, norm_one]
    norm_num
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_mem : ‖x‖ ∈ Set.range (algebraMap K ℝ) := norm_pi_withAbs_padic_mem_range x
  have hy_mem : ‖y‖ ∈ Set.range (algebraMap K ℝ) := norm_pi_withAbs_padic_mem_range y
  let halfK : K := WithAbs.toAbs (Rat.AbsoluteValue.padic 2) (1 / 2 : ℚ)
  have hhalf_alg : algebraMap K ℝ halfK = ‖x‖ := by
    rw [WithAbs.algebraMap_left_apply, WithAbs.ofAbs_toAbs, hx_norm]
    norm_num
  have hns_x : normScalar K (K := K) x = halfK := by
    simpa using normScalar_eq_of_algebraMap (K := K) hhalf_alg
  have hnorm_ns_x : ‖normScalar K (K := K) x‖ = 2 := by
    rw [hns_x, WithAbs.norm_toAbs_eq, show (1 / 2 : ℚ) = (2 : ℚ)⁻¹ by norm_num, map_inv₀,
      padic_two_apply_two]
    norm_num
  have hv_ne : ∀ j : Fin 2, (![x, y] : Fin 2 → Fin 2 → K) j ≠ 0 :=
    Fin.cases hx_ne (Fin.cases hy_ne fun i ↦ i.elim0)
  refine ⟨x, y, hx_ne, hy_ne, hx_norm, hy_norm, hx_mem, hy_mem, hnorm_ns_x, by linarith,
    nonarch_massera_schaffer_withAbs_padic_pi hx_ne hy_ne,
    nonarch_pecaric_rajic_withAbs_padic_pi Nat.zero_lt_two ![x, y] hv_ne⟩

end WithAbsPadicSubfield

/-! ### 3. Two-Dimensional Weighted `ℚ_[2]` Plane (`WeightedPadicPlane`) -/

/-- Concrete two-dimensional non-Archimedean normed linear space over `ℚ_[2]` with weighted
ultrametric norm `‖z‖ = max ‖z.fst‖ ((3 / 4) * ‖z.snd‖)`. -/
@[ext]
structure WeightedPadicPlane where
  /-- First `2`-adic coordinate. -/
  fst : ℚ_[2]
  /-- Second `2`-adic coordinate, weighted by `3 / 4` in the norm. -/
  snd : ℚ_[2]

namespace WeightedPadicPlane

/-- Underlying coordinate pair `(z.fst, z.snd)` of `z : WeightedPadicPlane`. -/
@[expose]
def toProd (z : WeightedPadicPlane) : ℚ_[2] × ℚ_[2] :=
  (z.fst, z.snd)

/-- Defining formula for `WeightedPadicPlane.toProd`. -/
theorem toProd_def (z : WeightedPadicPlane) : z.toProd = (z.fst, z.snd) :=
  rfl

@[simp, grind =]
theorem toProd_mk (a b : ℚ_[2]) : toProd ⟨a, b⟩ = (a, b) :=
  rfl

/-- Canonical equivalence `(ℚ_[2] × ℚ_[2]) ≃ WeightedPadicPlane`. -/
@[expose]
def ofProd : ℚ_[2] × ℚ_[2] ≃ WeightedPadicPlane where
  toFun p := ⟨p.1, p.2⟩
  invFun := toProd
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Defining formula for `WeightedPadicPlane.ofProd`. -/
theorem ofProd_def (p : ℚ_[2] × ℚ_[2]) : ofProd p = ⟨p.1, p.2⟩ :=
  rfl

@[simp, grind =]
theorem fst_ofProd (p : ℚ_[2] × ℚ_[2]) : (ofProd p).fst = p.1 :=
  rfl

@[simp, grind =]
theorem snd_ofProd (p : ℚ_[2] × ℚ_[2]) : (ofProd p).snd = p.2 :=
  rfl

@[simp, grind =]
theorem toProd_ofProd (p : ℚ_[2] × ℚ_[2]) : (ofProd p).toProd = p :=
  rfl

@[simp, grind =]
theorem ofProd_toProd (z : WeightedPadicPlane) : ofProd z.toProd = z :=
  rfl

theorem toProd_injective : Function.Injective toProd :=
  ofProd.symm.injective

instance : Zero WeightedPadicPlane := ⟨⟨0, 0⟩⟩
instance : Add WeightedPadicPlane := ⟨fun z w ↦ ⟨z.fst + w.fst, z.snd + w.snd⟩⟩
instance : Neg WeightedPadicPlane := ⟨fun z ↦ ⟨-z.fst, -z.snd⟩⟩
instance : Sub WeightedPadicPlane := ⟨fun z w ↦ ⟨z.fst - w.fst, z.snd - w.snd⟩⟩
instance {R : Type*} [SMul R ℚ_[2]] : SMul R WeightedPadicPlane :=
  ⟨fun c z ↦ ⟨c • z.fst, c • z.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : WeightedPadicPlane).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : WeightedPadicPlane).snd = 0 := rfl
@[simp, grind =] theorem add_fst (z w : WeightedPadicPlane) : (z + w).fst = z.fst + w.fst := rfl
@[simp, grind =] theorem add_snd (z w : WeightedPadicPlane) : (z + w).snd = z.snd + w.snd := rfl
@[simp, grind =] theorem neg_fst (z : WeightedPadicPlane) : (-z).fst = -z.fst := rfl
@[simp, grind =] theorem neg_snd (z : WeightedPadicPlane) : (-z).snd = -z.snd := rfl
@[simp, grind =] theorem sub_fst (z w : WeightedPadicPlane) : (z - w).fst = z.fst - w.fst := rfl
@[simp, grind =] theorem sub_snd (z w : WeightedPadicPlane) : (z - w).snd = z.snd - w.snd := rfl

@[simp, grind =]
theorem smul_fst {R : Type*} [SMul R ℚ_[2]] (c : R) (z : WeightedPadicPlane) :
    (c • z).fst = c • z.fst :=
  rfl

@[simp, grind =]
theorem smul_snd {R : Type*} [SMul R ℚ_[2]] (c : R) (z : WeightedPadicPlane) :
    (c • z).snd = c • z.snd :=
  rfl

instance : AddCommGroup WeightedPadicPlane where
  nsmul n z := n • z
  zsmul n z := n • z
  add_assoc := by intros; ext <;> exact add_assoc _ _ _
  zero_add := by intros; ext <;> exact zero_add _
  add_zero := by intros; ext <;> exact add_zero _
  nsmul_zero := by intros; ext <;> exact zero_smul ℕ _
  nsmul_succ := by intros; ext <;> exact succ_nsmul _ _
  sub_eq_add_neg := by intros; ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' := by intros; ext <;> exact zero_zsmul _
  zsmul_succ' := by intros; ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' := by intros; ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel := by intros; ext <;> exact neg_add_cancel _
  add_comm := by intros; ext <;> exact add_comm _ _

instance : Module ℚ_[2] WeightedPadicPlane where
  one_smul := by intros; ext <;> exact one_smul _ _
  mul_smul := by intros; ext <;> exact mul_smul _ _ _
  smul_zero := by intros; ext <;> exact smul_zero _
  smul_add := by intros; ext <;> exact smul_add _ _ _
  add_smul := by intros; ext <;> exact add_smul _ _ _
  zero_smul := by intros; ext <;> exact zero_smul _ _

instance : Norm WeightedPadicPlane where
  norm z := max ‖z.fst‖ ((3 / 4 : ℝ) * ‖z.snd‖)

instance : Dist WeightedPadicPlane where
  dist z w := ‖z - w‖

/-- Defining formula for the weighted ultrametric norm on `WeightedPadicPlane`. -/
theorem norm_def (z : WeightedPadicPlane) :
    ‖z‖ = max ‖z.fst‖ ((3 / 4 : ℝ) * ‖z.snd‖) :=
  rfl

@[simp, grind =]
theorem norm_mk (a b : ℚ_[2]) :
    ‖(⟨a, b⟩ : WeightedPadicPlane)‖ = max ‖a‖ ((3 / 4 : ℝ) * ‖b‖) :=
  rfl

private lemma norm_nonneg_aux (z : WeightedPadicPlane) : 0 ≤ ‖z‖ :=
  le_max_of_le_left (norm_nonneg z.fst)

private lemma norm_add_le_max_aux (z w : WeightedPadicPlane) :
    ‖z + w‖ ≤ max ‖z‖ ‖w‖ := by
  rw [norm_def, add_fst, add_snd]
  refine max_le ?_ ?_
  · exact (IsUltrametricDist.norm_add_le_max z.fst w.fst).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _))
  · calc
      (3 / 4 : ℝ) * ‖z.snd + w.snd‖
        ≤ (3 / 4 : ℝ) * max ‖z.snd‖ ‖w.snd‖ := by
          gcongr
          exact IsUltrametricDist.norm_add_le_max z.snd w.snd
      _ = max ((3 / 4 : ℝ) * ‖z.snd‖) ((3 / 4 : ℝ) * ‖w.snd‖) :=
          mul_max_of_nonneg _ _ (by norm_num)
      _ ≤ max ‖z‖ ‖w‖ := max_le_max (le_max_right _ _) (le_max_right _ _)

instance : NormedAddCommGroup WeightedPadicPlane where
  dist_self := by
    intro z
    change ‖z - z‖ = 0
    simp [norm_def]
  dist_comm := by
    intro z w
    change ‖z - w‖ = ‖w - z‖
    rw [norm_def, norm_def, sub_fst, sub_snd, sub_fst, sub_snd,
      norm_sub_rev z.fst w.fst, norm_sub_rev z.snd w.snd]
  dist_triangle := by
    intro x y z
    change ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖
    rw [show x - z = (x - y) + (y - z) from (sub_add_sub_cancel x y z).symm]
    exact (norm_add_le_max_aux _ _).trans
      (max_le_add_of_nonneg (norm_nonneg_aux _) (norm_nonneg_aux _))
  eq_of_dist_eq_zero := by
    intro z w h
    change ‖z - w‖ = 0 at h
    have h1 : ‖z.fst - w.fst‖ ≤ 0 := by simpa only [sub_fst] using (le_max_left _ _).trans h.le
    have h2 : (3 / 4 : ℝ) * ‖z.snd - w.snd‖ ≤ 0 := by
      simpa only [sub_snd] using (le_max_right _ _).trans h.le
    have hfst : z.fst - w.fst = 0 := norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hsnd : z.snd - w.snd = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    ext
    · exact sub_eq_zero.mp hfst
    · exact sub_eq_zero.mp hsnd
  dist_eq := by
    intro x y
    change ‖x - y‖ = ‖-x + y‖
    have h1 : (x - y).fst = -(-x + y).fst := by simp [sub_eq_add_neg, add_comm]
    have h2 : (x - y).snd = -(-x + y).snd := by simp [sub_eq_add_neg, add_comm]
    rw [norm_def, norm_def, h1, h2, norm_neg, norm_neg]

instance : IsUltrametricDist WeightedPadicPlane :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max_aux

instance : NormedSpace ℚ_[2] WeightedPadicPlane where
  norm_smul_le c z := by
    rw [norm_def, norm_def, smul_fst, smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
      show (3 / 4 : ℝ) * (‖c‖ * ‖z.snd‖) = ‖c‖ * ((3 / 4 : ℝ) * ‖z.snd‖) by ring,
      ← mul_max_of_nonneg _ _ (norm_nonneg c)]

/-- Every vector in `WeightedPadicPlane` has rational real norm, so `‖z‖` belongs to
`Set.range (algebraMap ℚ ℝ)`. -/
theorem norm_mem_range_rat (z : WeightedPadicPlane) :
    ‖z‖ ∈ Set.range (algebraMap ℚ ℝ) := by
  rw [norm_def]
  rcases le_total ‖z.fst‖ ((3 / 4 : ℝ) * ‖z.snd‖) with hle | hge
  · rw [max_eq_right hle]
    obtain ⟨q, hq⟩ := norm_padic_mem_range_rat z.snd
    refine ⟨(3 / 4 : ℚ) * q, ?_⟩
    rw [map_mul, hq]
    norm_num
  · rw [max_eq_left hge]
    exact norm_padic_mem_range_rat z.fst

/-- Unconditional non-Archimedean Massera–Schäffer inequality on `WeightedPadicPlane`. -/
theorem nonarch_massera_schaffer_weighted {x y : WeightedPadicPlane} (hx : x ≠ 0) (hy : y ≠ 0) :
    nonarchClarksonAngle ℚ (K := ℚ_[2]) x y ≤
      min
        ((1 / ‖normScalar ℚ (K := ℚ_[2]) x‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) x / normScalar ℚ (K := ℚ_[2]) y‖ * ‖y‖))
        ((1 / ‖normScalar ℚ (K := ℚ_[2]) y‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) y / normScalar ℚ (K := ℚ_[2]) x‖ * ‖x‖)) :=
  nonarch_massera_schaffer hx hy (norm_mem_range_rat x) (norm_mem_range_rat y)

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  have h := Padic.norm_p (p := 2)
  norm_num at h ⊢
  exact h

private lemma norm_three_padic : ‖(3 : ℚ_[2])‖ = 1 := by
  have h := (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
  simpa using h

private lemma norm_four_padic : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
  rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 by norm_num, norm_pow, norm_two_padic]
  norm_num

/-- At `x = ⟨2, 0⟩` and `y = ⟨2, 1⟩` in `WeightedPadicPlane`, the real norms are `‖x‖ = 1 / 2` and
`‖y‖ = 3 / 4` (`‖x‖ ≠ ‖y‖`), the `2`-adic norms of the transported scalars are `2` and `4` (both
strictly distinct from `‖x‖` and `‖y‖`), the left one-sided Massera–Schäffer bound equals `3 / 8`,
the right one-sided bound equals `1 / 4` (`1 / 4 < 3 / 8`, witnessing strict branch separation),
and `nonarchClarksonAngle ℚ (K := ℚ_[2]) x y = 1 / 4` attains the `min` bound with equality. -/
theorem strict_branch_separation_and_min_attainment :
    let x : WeightedPadicPlane := ⟨2, 0⟩
    let y : WeightedPadicPlane := ⟨2, 1⟩
    let leftBound : ℝ :=
      (1 / ‖normScalar ℚ (K := ℚ_[2]) x‖) *
        max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) x / normScalar ℚ (K := ℚ_[2]) y‖ * ‖y‖)
    let rightBound : ℝ :=
      (1 / ‖normScalar ℚ (K := ℚ_[2]) y‖) *
        max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) y / normScalar ℚ (K := ℚ_[2]) x‖ * ‖x‖)
    x ≠ 0 ∧ y ≠ 0 ∧
    ‖x‖ = 1 / 2 ∧ ‖y‖ = 3 / 4 ∧ ‖x‖ ≠ ‖y‖ ∧
    ‖x‖ ∈ Set.range (algebraMap ℚ ℝ) ∧ ‖y‖ ∈ Set.range (algebraMap ℚ ℝ) ∧
    ‖normScalar ℚ (K := ℚ_[2]) x‖ = 2 ∧ ‖normScalar ℚ (K := ℚ_[2]) y‖ = 4 ∧
    leftBound = 3 / 8 ∧ rightBound = 1 / 4 ∧ rightBound < leftBound ∧
    nonarchClarksonAngle ℚ (K := ℚ_[2]) x y = 1 / 4 ∧
    nonarchClarksonAngle ℚ (K := ℚ_[2]) x y = min leftBound rightBound := by
  let x : WeightedPadicPlane := ⟨2, 0⟩
  let y : WeightedPadicPlane := ⟨2, 1⟩
  have hx_norm : ‖x‖ = 1 / 2 := by
    rw [norm_mk, norm_two_padic, norm_zero]
    norm_num
  have hy_norm : ‖y‖ = 3 / 4 := by
    rw [norm_mk, norm_two_padic, norm_one]
    norm_num
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (by rw [hy_norm]; norm_num)
  have hsub_norm : ‖x - y‖ = 3 / 4 := by
    have hsub : x - y = ⟨0, -1⟩ := by ext <;> simp [x, y]
    rw [hsub, norm_mk, norm_zero, norm_neg, norm_one]
    norm_num
  have hns_x : normScalar ℚ (K := ℚ_[2]) x = 1 / 2 := by
    have hqx : ((1 / 2 : ℚ) : ℝ) = ‖x‖ := by rw [hx_norm]; norm_num
    simpa using normScalar_rat_eq_ratCast (K := ℚ_[2]) hqx
  have hns_y : normScalar ℚ (K := ℚ_[2]) y = 3 / 4 := by
    have hqy : ((3 / 4 : ℚ) : ℝ) = ‖y‖ := by rw [hy_norm]; norm_num
    simpa using normScalar_rat_eq_ratCast (K := ℚ_[2]) hqy
  have hnorm_ns_x : ‖normScalar ℚ (K := ℚ_[2]) x‖ = 2 := by
    rw [hns_x, one_div, norm_inv, norm_two_padic]
    norm_num
  have hnorm_ns_y : ‖normScalar ℚ (K := ℚ_[2]) y‖ = 4 := by
    rw [hns_y, norm_div, norm_three_padic, norm_four_padic]
    norm_num
  have hthree_ne : (3 : ℚ_[2]) ≠ 0 := norm_pos_iff.mp (by rw [norm_three_padic]; norm_num)
  have htwo_ne : (2 : ℚ_[2]) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
  have hfour_ne : (4 : ℚ_[2]) ≠ 0 := norm_pos_iff.mp (by rw [norm_four_padic]; norm_num)
  have hratio_xy : ‖1 - normScalar ℚ (K := ℚ_[2]) x / normScalar ℚ (K := ℚ_[2]) y‖ = 1 := by
    have hval : (1 : ℚ_[2]) - (1 / 2) / (3 / 4) = 1 / 3 := by
      field_simp [htwo_ne, hthree_ne, hfour_ne]
      norm_num
    rw [hns_x, hns_y, hval, one_div, norm_inv, norm_three_padic, inv_one]
  have hratio_yx : ‖1 - normScalar ℚ (K := ℚ_[2]) y / normScalar ℚ (K := ℚ_[2]) x‖ = 2 := by
    have hval : (1 : ℚ_[2]) - (3 / 4) / (1 / 2) = -(1 / 2) := by
      field_simp [htwo_ne, hfour_ne]
      norm_num
    rw [hns_y, hns_x, hval, norm_neg, one_div, norm_inv, norm_two_padic]
    norm_num
  have hleft :
      (1 / ‖normScalar ℚ (K := ℚ_[2]) x‖) *
        max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) x / normScalar ℚ (K := ℚ_[2]) y‖ * ‖y‖) =
        3 / 8 := by
    rw [hnorm_ns_x, hsub_norm, hratio_xy, hy_norm]
    norm_num
  have hright :
      (1 / ‖normScalar ℚ (K := ℚ_[2]) y‖) *
        max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[2]) y / normScalar ℚ (K := ℚ_[2]) x‖ * ‖x‖) =
        1 / 4 := by
    rw [hnorm_ns_y, hsub_norm, hratio_yx, hx_norm]
    norm_num
  have hangle : nonarchClarksonAngle ℚ (K := ℚ_[2]) x y = 1 / 4 := by
    have hvec :
        (normScalar ℚ (K := ℚ_[2]) x)⁻¹ • x - (normScalar ℚ (K := ℚ_[2]) y)⁻¹ • y =
          ⟨4 / 3, -(4 / 3)⟩ := by
      rw [hns_x, hns_y]
      ext
      · simp only [sub_fst, smul_fst, x, y, smul_eq_mul]
        field_simp [htwo_ne, hthree_ne, hfour_ne]
        norm_num
      · simp only [sub_snd, smul_snd, x, y, smul_eq_mul, mul_zero, mul_one, zero_sub]
        field_simp [hthree_ne, hfour_ne]
    have hfour_thirds : ‖(4 / 3 : ℚ_[2])‖ = 1 / 4 := by
      rw [norm_div, norm_four_padic, norm_three_padic, div_one]
    rw [nonarchClarksonAngle_def, hvec, norm_mk, norm_neg, hfour_thirds]
    norm_num
  refine ⟨hx_ne, hy_ne, hx_norm, hy_norm, by linarith, norm_mem_range_rat x, norm_mem_range_rat y,
    hnorm_ns_x, hnorm_ns_y, hleft, hright, by linarith, hangle, ?_⟩
  rw [hangle, hleft, hright]
  norm_num

end WeightedPadicPlane

/-! ### 4. Infinite-Dimensional `p`-Adic Banach Space `lp (fun _ : α ↦ ℚ_[p]) ⊤` -/

section LpTopPadic

/-- Paper-scoped ultrametric distance instance on the `p`-adic Banach space
`lp (fun _ : α ↦ ℚ_[p]) ⊤` of bounded `ℚ_[p]`-valued families. -/
scoped instance instIsUltrametricDistLpTopPadic {p : ℕ} [Fact p.Prime] {α : Type*} :
    IsUltrametricDist (lp (fun _ : α ↦ ℚ_[p]) ⊤) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun f g ↦
    lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg f)) fun i ↦
      (IsUltrametricDist.norm_add_le_max (f i) (g i)).trans
        (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f i)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero g i))

/-- By discreteness of `{p ^ k : k ∈ ℤ}` away from `0`, every bounded `p`-adic family
`u : lp (fun _ : α ↦ ℚ_[p]) ⊤` attains its supremum norm at some coordinate (or vanishes), so `‖u‖`
lies in `Set.range (algebraMap ℚ ℝ)`. -/
theorem norm_lp_top_padic_mem_range_rat {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    (u : lp (fun _ : α ↦ ℚ_[p]) ⊤) :
    ‖u‖ ∈ Set.range (algebraMap ℚ ℝ) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨0, ?_⟩
    rw [lp.eq_zero' u]
    simp
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, by simp⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hp_one_lt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_one_lt
  have hdiv_lt : ‖u‖ / p < ‖u‖ := div_lt_self hu_pos hp_one_lt
  obtain ⟨_, ⟨i₀, rfl⟩, hi₀_gt, _⟩ := (lp.isLUB_norm u).exists_between hdiv_lt
  have hui₀_pos : 0 < ‖u i₀‖ := (div_pos hu_pos hp_pos).trans hi₀_gt
  have hui₀_ne : u i₀ ≠ 0 := norm_pos_iff.mp hui₀_pos
  obtain ⟨m, hm⟩ := Padic.padicNormE.image hui₀_ne
  have hm' : ‖u i₀‖ = (p : ℝ) ^ (-m) := by
    rw [hm]
    push_cast
    rfl
  have hmax : ‖u‖ = ‖u i₀‖ := by
    refine le_antisymm (lp.norm_le_of_forall_le hui₀_pos.le fun j ↦ ?_)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero u i₀)
    rcases eq_or_ne (u j) 0 with huj0 | huj
    · rw [huj0, norm_zero]
      exact hui₀_pos.le
    · obtain ⟨n, hn⟩ := Padic.padicNormE.image huj
      have hn' : ‖u j‖ = (p : ℝ) ^ (-n) := by
        rw [hn]
        push_cast
        rfl
      by_contra! hlt
      have hexp_lt : -m < -n := by
        rw [hm', hn'] at hlt
        exact (zpow_lt_zpow_iff_right₀ hp_one_lt).mp hlt
      have hexp_le : -m + 1 ≤ -n := Int.add_one_le_iff.mpr hexp_lt
      have hmul_le : ‖u i₀‖ * p ≤ ‖u j‖ := by
        rw [hm', hn', ← zpow_add_one₀ hp_pos.ne' (-m)]
        exact zpow_le_zpow_right₀ hp_one_lt.le hexp_le
      have huj_le : ‖u j‖ ≤ ‖u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero u j
      have hu_lt : ‖u‖ < ‖u i₀‖ * p := (div_lt_iff₀ hp_pos).mp hi₀_gt
      linarith
  rw [hmax]
  exact norm_padic_mem_range_rat (u i₀)

/-- Unconditional non-Archimedean Massera–Schäffer inequality on `lp (fun _ : α ↦ ℚ_[p]) ⊤` for any
prime `p` and arbitrary (possibly infinite) index type `α`. -/
theorem nonarch_massera_schaffer_lp_top_padic {p : ℕ} [Fact p.Prime] {α : Type*}
    {x y : lp (fun _ : α ↦ ℚ_[p]) ⊤} (hx : x ≠ 0) (hy : y ≠ 0) :
    nonarchClarksonAngle ℚ (K := ℚ_[p]) x y ≤
      min
        ((1 / ‖normScalar ℚ (K := ℚ_[p]) x‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[p]) x / normScalar ℚ (K := ℚ_[p]) y‖ * ‖y‖))
        ((1 / ‖normScalar ℚ (K := ℚ_[p]) y‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[p]) y / normScalar ℚ (K := ℚ_[p]) x‖ * ‖x‖)) :=
  nonarch_massera_schaffer hx hy
    (norm_lp_top_padic_mem_range_rat x) (norm_lp_top_padic_mem_range_rat y)

/-- Unconditional non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality on
`lp (fun _ : α ↦ ℚ_[p]) ⊤` for any prime `p`, arbitrary index type `α`, and `0 < n`. -/
theorem nonarch_pecaric_rajic_lp_top_padic {p : ℕ} [Fact p.Prime] {α : Type*}
    {n : ℕ} (hn : 0 < n) (x : Fin n → lp (fun _ : α ↦ ℚ_[p]) ⊤) (hx : ∀ j, x j ≠ 0) :
    ‖∑ j, (normScalar ℚ (K := ℚ_[p]) (x j))⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖normScalar ℚ (K := ℚ_[p]) (x k)‖) *
          max ‖∑ j, x j‖
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              fun j ↦
                ‖1 - normScalar ℚ (K := ℚ_[p]) (x k) / normScalar ℚ (K := ℚ_[p]) (x j)‖ *
                  ‖x j‖) :=
  nonarch_massera_schaffer_maligranda_pecaric_rajic hn x hx
    (fun j ↦ norm_lp_top_padic_mem_range_rat (x j))

private lemma linearIndependent_lp_single_top {p : ℕ} [Fact p.Prime] {ι α : Type*}
    [DecidableEq α] {f : ι → α} (hf : Function.Injective f) {c : ι → ℚ_[p]}
    (hc : ∀ j, c j ≠ 0) :
    LinearIndependent ℚ_[p]
      (fun j : ι ↦ lp.single (E := fun _ : α ↦ ℚ_[p]) ⊤ (f j) (c j)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hval := congrArg (fun u : lp (fun _ : α ↦ ℚ_[p]) ⊤ ↦ u (f i)) hsum
  rw [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply,
    Finset.sum_eq_single i] at hval
  · rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_eq_zero] at hval
    exact hval.resolve_right (hc i)
  · intro j _ hji
    rw [lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_ne (E := fun _ : α ↦ ℚ_[p]) ⊤ (f j) (c j) (hf.ne hji.symm),
      smul_zero]
  · intro hi_notMem
    exact False.elim (hi_notMem hi)

/-- The `p`-adic Banach sequence space `lp (fun _ : ℕ ↦ ℚ_[p]) ⊤` (`ℓ^∞(ℕ, ℚ_[p])`) is
infinite-dimensional over `ℚ_[p]`. -/
theorem not_finiteDimensional_lp_top_padic {p : ℕ} [Fact p.Prime] :
    ¬ FiniteDimensional ℚ_[p] (lp (fun _ : ℕ ↦ ℚ_[p]) ⊤) := by
  intro hfd
  have hlin : LinearIndependent ℚ_[p]
      (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℚ_[p]) ⊤ n (1 : ℚ_[p])) :=
    linearIndependent_lp_single_top Function.injective_id (fun _ ↦ one_ne_zero)
  have hfin : Finite ℕ := hlin.finite_of_isNoetherian
  exact hfin.false

/-- Joint infinite-dimensional `2`-adic Banach space witness on `lp (fun _ : ℕ ↦ ℚ_[2]) ⊤`:
the coordinate vectors `v 0 = lp.single ⊤ 0 2⁻¹`, `v 1 = lp.single ⊤ 1 1`, and
`v 2 = lp.single ⊤ 2 2` are linearly independent over `ℚ_[2]` in an infinite-dimensional
ultrametric Banach space, have pairwise distinct rational norms `2, 1, 1 / 2` with
`‖normScalar ℚ (v 0)‖ ≠ ‖v 0‖`, and satisfy both `nonarch_massera_schaffer` (on `v 0, v 2`) and
`nonarch_massera_schaffer_maligranda_pecaric_rajic` (on `v`). -/
theorem exists_infinite_dim_padic_pecaric_rajic_witness :
    ¬ FiniteDimensional ℚ_[2] (lp (fun _ : ℕ ↦ ℚ_[2]) ⊤) ∧
    ∃ v : Fin 3 → lp (fun _ : ℕ ↦ ℚ_[2]) ⊤,
      LinearIndependent ℚ_[2] v ∧
      (∀ j : Fin 3, v j ≠ 0) ∧
      ‖v 0‖ = 2 ∧ ‖v 1‖ = 1 ∧ ‖v 2‖ = 1 / 2 ∧
      (∀ j : Fin 3, ‖v j‖ ∈ Set.range (algebraMap ℚ ℝ)) ∧
      ‖normScalar ℚ (K := ℚ_[2]) (v 0)‖ ≠ ‖v 0‖ ∧
      nonarchClarksonAngle ℚ (K := ℚ_[2]) (v 0) (v 2) ≤
        min
          ((1 / ‖normScalar ℚ (K := ℚ_[2]) (v 0)‖) *
            max ‖v 0 - v 2‖
              (‖1 - normScalar ℚ (K := ℚ_[2]) (v 0) / normScalar ℚ (K := ℚ_[2]) (v 2)‖ *
                ‖v 2‖))
          ((1 / ‖normScalar ℚ (K := ℚ_[2]) (v 2)‖) *
            max ‖v 0 - v 2‖
              (‖1 - normScalar ℚ (K := ℚ_[2]) (v 2) / normScalar ℚ (K := ℚ_[2]) (v 0)‖ *
                ‖v 0‖)) ∧
      ‖∑ j : Fin 3, (normScalar ℚ (K := ℚ_[2]) (v j))⁻¹ • v j‖ ≤
        Finset.univ.inf' Finset.univ_nonempty fun k ↦
          (1 / ‖normScalar ℚ (K := ℚ_[2]) (v k)‖) *
            max ‖∑ j : Fin 3, v j‖
              (Finset.univ.sup' Finset.univ_nonempty fun j ↦
                ‖1 - normScalar ℚ (K := ℚ_[2]) (v k) / normScalar ℚ (K := ℚ_[2]) (v j)‖ *
                  ‖v j‖) := by
  refine ⟨not_finiteDimensional_lp_top_padic, ?_⟩
  let c : Fin 3 → ℚ_[2] := ![(2 : ℚ_[2])⁻¹, 1, 2]
  let v : Fin 3 → lp (fun _ : ℕ ↦ ℚ_[2]) ⊤ :=
    fun j ↦ lp.single (E := fun _ : ℕ ↦ ℚ_[2]) ⊤ j.val (c j)
  have htwo_norm : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
    have h := Padic.norm_p (p := 2)
    norm_num at h ⊢
    exact h
  have htwo_ne : (2 : ℚ_[2]) ≠ 0 := norm_pos_iff.mp (by rw [htwo_norm]; norm_num)
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := by
    intro j
    fin_cases j
    · exact inv_ne_zero htwo_ne
    · exact one_ne_zero
    · exact htwo_ne
  have hv_lin : LinearIndependent ℚ_[2] v :=
    linearIndependent_lp_single_top Fin.val_injective hc_ne
  have hv_ne : ∀ j : Fin 3, v j ≠ 0 := fun j ↦ hv_lin.ne_zero j
  have hv0_norm : ‖v 0‖ = 2 := by
    simp only [v, c, lp.norm_single ENNReal.zero_lt_top, Matrix.cons_val_zero, norm_inv, htwo_norm]
    norm_num
  have hv1_norm : ‖v 1‖ = 1 := by
    simp only [v, c, lp.norm_single ENNReal.zero_lt_top, Matrix.cons_val_one,
      Matrix.cons_val_zero, norm_one]
  have hv2_norm : ‖v 2‖ = 1 / 2 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℚ_[2]) ⊤ 2 (2 : ℚ_[2])‖ = 1 / 2
    rw [lp.norm_single ENNReal.zero_lt_top, htwo_norm]
  have hns_v0 : normScalar ℚ (K := ℚ_[2]) (v 0) = 2 := by
    have hq : ((2 : ℚ) : ℝ) = ‖v 0‖ := by rw [hv0_norm]; norm_num
    simpa using normScalar_rat_eq_ratCast (K := ℚ_[2]) hq
  have hnorm_ns_v0 : ‖normScalar ℚ (K := ℚ_[2]) (v 0)‖ = 1 / 2 := by
    rw [hns_v0, htwo_norm]
  exact ⟨v, hv_lin, hv_ne, hv0_norm, hv1_norm, hv2_norm,
    fun j ↦ norm_lp_top_padic_mem_range_rat (v j),
    by rw [hnorm_ns_v0, hv0_norm]; norm_num,
    nonarch_massera_schaffer_lp_top_padic (hv_ne 0) (hv_ne 2),
    nonarch_pecaric_rajic_lp_top_padic (by decide) v hv_ne⟩

end LpTopPadic

end Papers.arxiv_2606_01740

end
