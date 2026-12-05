module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Defs
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Discrete Bourgain–Morrey Spaces: Structural Properties, Embeddings, and Dual Inclusions

This module formalizes the structural theory of the discrete Bourgain–Morrey sequence spaces
$\ell^p_{q, r}(\mathbb{Z})$ under standard Lean axioms, covering density of finitely supported
sequences, separability, continuous embeddings between $\ell^1(\mathbb{Z})$,
$\ell^p_{q, r}(\mathbb{Z})$, and $\ell^r(\mathbb{Z})$, the endpoint collapse
$\ell^p_{q, 1}(\mathbb{Z}) \simeq \ell^1(\mathbb{Z})$ with dual $\ell^\infty(\mathbb{Z})$,
strict-inclusion counterexamples for $r > 1$ and $r > q$, and the canonical dual inclusions
$\ell^{r'}(\mathbb{Z}) \hookrightarrow (\ell^p_{q, r}(\mathbb{Z}))^* \hookrightarrow
\ell^\infty(\mathbb{Z})$.

## Main declarations

* **Density of $c_{00}(\mathbb{Z})$ and separability**:
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.tendsto_finsetProj`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.tendsto_symmInterval_finsetProj`:
    finite-set and symmetric-interval truncation convergence in $\ell^p_{q, r}(\mathbb{Z})$ for
    $1 \le p \le \infty$ and $1 \le r < \infty$.
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.denseRange_ofFinitelySupported`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.topologicalClosure_c00_eq_top`: density of
    $c_{00}(\mathbb{Z})$ in $\ell^p_{q, r}(\mathbb{Z})$ for $1 \le p < q \le \infty$,
    $1 \le r < \infty$.
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.separableSpace`: separability of
    $\ell^p_{q, r}(\mathbb{Z})$ for $1 \le p < q \le \infty$ and $1 \le r < \infty$.
* **Continuous embeddings $\ell^1 \hookrightarrow \ell^p_{q, r} \hookrightarrow \ell^r$ and
  endpoint $r = 1$**:
  - `Papers.«arxiv-2602.00322».memBourgainMorrey_of_memℓp_one`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.ofLpOne`: continuous linear embedding
    $\ell^1(\mathbb{Z}) \hookrightarrow \ell^p_{q, r}(\mathbb{Z})$ with operator norm
    $\|e^0\|_{\ell^p_{q, r}}$.
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.denseRange_ofLpOne`: density of $\ell^1$ in
    $\ell^p_{q, r}$ for $r < \infty$.
  - `Papers.«arxiv-2602.00322».memℓp_of_memBourgainMorrey`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.toLp`: continuous contractive embedding
    $\ell^p_{q, r}(\mathbb{Z}) \hookrightarrow \ell^r(\mathbb{Z})$ for all
    $1 \le p \le \infty$ and $1 \le r \le \infty$.
  - `Papers.«arxiv-2602.00322».memBourgainMorrey_iff_memℓp_of_le`: equality
    $\ell^p_{q, r}(\mathbb{Z}) = \ell^r(\mathbb{Z})$ with explicit norm bound when $r \le p$.
  - `Papers.«arxiv-2602.00322».memBourgainMorrey_one_iff`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.equivLpOne`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.dualEquivLpInfty`: endpoint identification
    $\ell^p_{q, 1}(\mathbb{Z}) \simeq \ell^1(\mathbb{Z})$ and dual
    $(\ell^p_{q, 1}(\mathbb{Z}))^* \simeq \ell^\infty(\mathbb{Z})$.
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.denseRange_toLp`: density of $\ell^p_{q, r}$
    in $\ell^r$ for $r < \infty$.
* **Strict inclusions and dual inclusions**:
  - `Papers.«arxiv-2602.00322».harmonicPosSeq`,
    `Papers.«arxiv-2602.00322».exists_memBourgainMorrey_not_memℓp_one`: strict inclusion
    $\ell^1 \subsetneq \ell^p_{q, r}$ for $1 \le p < q < \infty$ and $1 < r < \infty$.
  - `Papers.«arxiv-2602.00322».symmPowerSeq`,
    `Papers.«arxiv-2602.00322».exists_memℓp_not_memBourgainMorrey`: strict inclusion
    $\ell^p_{q, r} \subsetneq \ell^r$ for $1 \le p < q < r < \infty$.
  - `Papers.«arxiv-2602.00322».embeddings_and_strict_inclusions`: unified packaging of the
    embedding hierarchy.
  - `Papers.«arxiv-2602.00322».BourgainMorreySeq.dualFromLpConj`,
    `Papers.«arxiv-2602.00322».BourgainMorreySeq.dualToLpInfty`: continuous injective dual
    embeddings $\ell^{r'}(\mathbb{Z}) \hookrightarrow (\ell^p_{q, r}(\mathbb{Z}))^*
    \hookrightarrow \ell^\infty(\mathbb{Z})$.

## Source correspondence

* Section 2:
  - Theorem 2.1 (`\label{Density}`): `BourgainMorreySeq.denseRange_ofFinitelySupported`,
    `BourgainMorreySeq.topologicalClosure_c00_eq_top`, `BourgainMorreySeq.separableSpace`.
  - Proposition 2.2: `embeddings_and_strict_inclusions`.
* Section 4 (`\label{sec:properties}`):
  - Proof of density & Corollary 4.1 (Separability): `BourgainMorreySeq.tendsto_finsetProj`,
    `BourgainMorreySeq.tendsto_symmInterval_finsetProj`,
    `BourgainMorreySeq.denseRange_ofFinitelySupported`, `BourgainMorreySeq.separableSpace`.
  - Proposition 4.2 (`\label{contencion}`): `memBourgainMorrey_of_memℓp_one`,
    `BourgainMorreySeq.ofLpOne`, `BourgainMorreySeq.norm_ofLpOne_eq`.
  - Corollary 4.3 (`\label{cor:density-L1}`): `BourgainMorreySeq.denseRange_ofLpOne`.
  - Proposition 4.4 (`\label{contentiononlr}`): `memℓp_of_memBourgainMorrey`,
    `BourgainMorreySeq.toLp`, `BourgainMorreySeq.norm_toLp_le`.
  - Remark 4.5 (`\label{rem:l1_case}`): `memBourgainMorrey_one_iff`,
    `BourgainMorreySeq.equivLpOne`.
  - Corollary 4.6 (`\label{cor:lpqr-dense-in-lr}`): `BourgainMorreySeq.denseRange_toLp`.
  - Corollary 4.7 (`\label{cor:endpoint-duality}`): `BourgainMorreySeq.dualEquivLpInfty`.
  - Example 4.8: `harmonicPosSeq`, `not_memℓp_one_harmonicPosSeq`,
    `memBourgainMorrey_harmonicPosSeq`, `exists_memBourgainMorrey_not_memℓp_one`.
  - Example 4.9 (`\label{ex:strict_inclusion_r_greater_q}`): `symmPowerSeq`,
    `memℓp_symmPowerSeq`, `not_memBourgainMorrey_symmPowerSeq`,
    `exists_memℓp_not_memBourgainMorrey`.
  - Corollary 4.10 (Dual inclusions): `BourgainMorreySeq.dualFromLpConj`,
    `BourgainMorreySeq.dualToLpInfty`.

## Formalization notes

None.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 1: Density of `c₀₀(ℤ)`, coordinate projections, and separability -/

namespace BourgainMorreySeq

section DensityAndSeparability

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Finite-set coordinate truncations `finsetProj A x` converge to `x` in
$\ell^p_{q, r}(\mathbb{Z})$ along the directed filter `atTop` on `Finset ℤ` whenever
$1 \le p \le \infty$ and $1 \le r < \infty$. -/
theorem tendsto_finsetProj (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    Tendsto (fun A : Finset ℤ ↦ finsetProj A x) atTop (𝓝 x) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum : Summable fun jk : ℕ × ℤ ↦ ‖toDyadicLp x jk‖ ^ r.toReal :=
    (lp.memℓp (toDyadicLp x)).summable hrpos
  have htail :
      Tendsto (fun F : Finset (ℕ × ℤ) ↦ ∑' jk : { jk // jk ∉ F }, ‖toDyadicLp x jk‖ ^ r.toReal)
        atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_tsum_compl_atTop_zero
      (f := fun jk : ℕ × ℤ ↦ ENNReal.ofReal (‖toDyadicLp x jk‖ ^ r.toReal))
      hsum.tsum_ofReal_ne_top
    have ht_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simp only [ENNReal.toReal_zero] at ht_real
    refine ht_real.congr' ?_
    filter_upwards with F
    have hsub : Summable fun jk : { jk // jk ∉ F } ↦ ‖toDyadicLp x jk‖ ^ r.toReal :=
      hsum.comp_injective Subtype.coe_injective
    have hof : (∑' jk : { jk // jk ∉ F }, ENNReal.ofReal (‖toDyadicLp x jk‖ ^ r.toReal)) =
        ENNReal.ofReal (∑' jk : { jk // jk ∉ F }, ‖toDyadicLp x jk‖ ^ r.toReal) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsub).symm
    dsimp only [Function.comp_def]
    rw [hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  have hev : ∀ᶠ F : Finset (ℕ × ℤ) in atTop,
      ∑' jk : { jk // jk ∉ F }, ‖toDyadicLp x jk‖ ^ r.toReal < ε ^ r.toReal :=
    htail.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε r.toReal))
  obtain ⟨F, hF⟩ := hev.exists
  let U : Finset ℤ := F.biUnion fun jk ↦ dyadicInterval jk.1 jk.2
  rw [eventually_atTop]
  refine ⟨U, fun A hUA ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  let d : BourgainMorreySeq p q r := x - finsetProj A x
  have hd_le : ∀ l : ℤ, |d l| ≤ |x l| := fun l ↦ by
    change |x l - finsetProj A x l| ≤ |x l|
    rw [finsetProj_apply]
    split_ifs <;> simp
  have hd_zero : ∀ jk ∈ F, toDyadicLp d jk = 0 := by
    intro jk hjk
    ext ⟨l, hl⟩
    have hlA : l ∈ A := hUA (Finset.mem_biUnion.mpr ⟨jk, hjk, hl⟩)
    simp [d, hlA]
  have hd_rpow : ∑' jk : ℕ × ℤ, ‖toDyadicLp d jk‖ ^ r.toReal ≤
      ∑' jk : { jk // jk ∉ F }, ‖toDyadicLp x jk‖ ^ r.toReal := by
    have hd_sum : Summable fun jk : ℕ × ℤ ↦ ‖toDyadicLp d jk‖ ^ r.toReal :=
      (lp.memℓp (toDyadicLp d)).summable hrpos
    rw [← hd_sum.sum_add_tsum_subtype_compl F]
    have hzero_sum : (∑ jk ∈ F, ‖toDyadicLp d jk‖ ^ r.toReal) = 0 :=
      Finset.sum_eq_zero fun jk hjk ↦ by rw [hd_zero jk hjk, norm_zero, Real.zero_rpow hrpos.ne']
    rw [hzero_sum, zero_add]
    refine Summable.tsum_le_tsum (fun jk ↦ ?_) (hd_sum.comp_injective Subtype.coe_injective)
      (hsum.comp_injective Subtype.coe_injective)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hrpos.le
    exact norm_dyadicSlice_le_of_abs_le hd_le jk.1
  change ‖d‖ < ε
  rw [← Real.rpow_lt_rpow_iff (norm_nonneg d) hε.le hrpos, ← norm_toDyadicLp d,
    lp.norm_rpow_eq_tsum hrpos]
  exact hd_rpow.trans_lt hF

/-- Symmetric interval truncations `finsetProj (Finset.Icc (-N) N) x` converge to `x` in
$\ell^p_{q, r}(\mathbb{Z})$ as $N \to \infty$ whenever $1 \le p \le \infty$ and
$1 \le r < \infty$. -/
theorem tendsto_symmInterval_finsetProj (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    Tendsto (fun N : ℕ ↦ finsetProj (Finset.Icc (-(N : ℤ)) (N : ℤ)) x) atTop (𝓝 x) := by
  refine (tendsto_finsetProj hr x).comp ?_
  rw [tendsto_atTop_atTop]
  intro A
  refine ⟨A.sup Int.natAbs, fun N hN l hl ↦ ?_⟩
  rw [Finset.mem_Icc]
  have habs : l.natAbs ≤ N := (Finset.le_sup hl).trans hN
  have hcast : |l| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr habs
  exact abs_le.mp hcast

/-- The linear inclusion `ofFinitelySupported` of $c_{00}(\mathbb{Z})$ into
$\ell^p_{q, r}(\mathbb{Z})$ has dense range whenever $1 \le p < q \le \infty$ and
$1 \le r < \infty$. -/
theorem denseRange_ofFinitelySupported (hpq : p < q) (hr : r ≠ ∞) :
    DenseRange (ofFinitelySupported (p := p) (q := q) (r := r) hpq) := by
  refine Metric.denseRange_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨A, hA⟩ := ((Metric.tendsto_nhds.mp (tendsto_finsetProj hr x) ε hε).and
    (eventually_ge_atTop (∅ : Finset ℤ))).exists
  obtain ⟨y, hy⟩ := finsetProj_mem_range_ofFinitelySupported hpq A x
  exact ⟨y, by simpa [hy, dist_comm] using hA.1⟩

/-- The topological closure of the range of `ofFinitelySupported` in $\ell^p_{q, r}(\mathbb{Z})$
is the whole space whenever $1 \le p < q \le \infty$ and $1 \le r < \infty$. -/
theorem topologicalClosure_c00_eq_top (hpq : p < q) (hr : r ≠ ∞) :
    (LinearMap.range (ofFinitelySupported (p := p) (q := q) (r := r) hpq)).topologicalClosure =
      ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (denseRange_ofFinitelySupported hpq hr)

/-- The discrete Bourgain–Morrey sequence space $\ell^p_{q, r}(\mathbb{Z})$ is separable for all
$1 \le p < q \le \infty$ and $1 \le r < \infty$. -/
theorem separableSpace (hpq : p < q) (hr : r ≠ ∞) :
    TopologicalSpace.SeparableSpace (BourgainMorreySeq p q r) := by
  have _ : TopologicalSpace.SeparableSpace
      (lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r) := by
    have _ : ∀ jk : ℕ × ℤ,
        TopologicalSpace.SeparableSpace (lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) :=
      fun jk ↦ lp.separableSpace hpq.ne_top
    exact lp.separableSpace hr
  exact (toDyadicLp (p := p) (q := q) (r := r)).isometry.isEmbedding.separableSpace

end DensityAndSeparability

end BourgainMorreySeq

/-! ### Section 2: Continuous embedding `ℓ¹(ℤ) ↪ ℓ^p_{q,r}(ℤ)` and density of `ℓ¹(ℤ)` -/

section LpOneEmbedding

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

private theorem summable_smul_unitVec (hpq : p < q) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    Summable fun m : ℤ ↦ y m • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq m := by
  have hy1 : Summable fun m : ℤ ↦ |y m| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp y).summable (by simp)
  refine Summable.of_norm_bounded (hy1.mul_right
    ‖BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq 0‖) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, BourgainMorreySeq.norm_unitVec_eq hpq m]

private theorem tsum_smul_unitVec_apply (hpq : p < q) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    (∑' m : ℤ, y m • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq m) k = y k := by
  have hsum := summable_smul_unitVec (p := p) (q := q) (r := r) hpq y
  have heval := (BourgainMorreySeq.evalCLM (p := p) (q := q) (r := r) k).map_tsum hsum
  simp only [BourgainMorreySeq.evalCLM_apply] at heval
  rw [heval]
  have hterm : (fun m : ℤ ↦
      (y m • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq m) k) =
      fun m : ℤ ↦ if m = k then y k else 0 := by
    ext m
    rw [BourgainMorreySeq.smul_apply, BourgainMorreySeq.unitVec_apply]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  rw [hterm, tsum_ite_eq]

/-- Every absolutely summable sequence $y \in \ell^1(\mathbb{Z})$ belongs to
$\ell^p_{q, r}(\mathbb{Z})$ whenever $1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
theorem memBourgainMorrey_of_memℓp_one (hpq : p < q) {y : ℤ → ℝ} (hy : Memℓp y 1) :
    MemBourgainMorrey p q r y := by
  let yl : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨y, hy⟩
  let s : BourgainMorreySeq p q r :=
    ∑' m : ℤ, yl m • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq m
  have hs : ⇑s = y := funext fun k ↦ tsum_smul_unitVec_apply hpq yl k
  exact hs ▸ s.mem

namespace BourgainMorreySeq

/-- Continuous linear embedding $\ell^1(\mathbb{Z}) \hookrightarrow \ell^p_{q, r}(\mathbb{Z})$
for $1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
def ofLpOne (hpq : p < q) : lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] BourgainMorreySeq p q r :=
  LinearMap.mkContinuous
    { toFun y := ⟨⇑y, by exact memBourgainMorrey_of_memℓp_one hpq (lp.memℓp y)⟩
      map_add' _ _ := by ext k; rfl
      map_smul' _ _ := by ext k; rfl }
    ‖unitVec (p := p) (q := q) (r := r) hpq 0‖
    (fun y ↦ by
      let z : BourgainMorreySeq p q r :=
        ⟨⇑y, by exact memBourgainMorrey_of_memℓp_one hpq (lp.memℓp y)⟩
      have htsum : z = ∑' m : ℤ, y m • unitVec (p := p) (q := q) (r := r) hpq m := by
        ext k
        exact (tsum_smul_unitVec_apply hpq y k).symm
      change ‖z‖ ≤ ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ * ‖y‖
      rw [htsum]
      have hy1 : Summable fun m : ℤ ↦ |y m| := by
        simpa [Real.norm_eq_abs] using (lp.memℓp y).summable (by simp)
      have hnorm_sum :
          Summable fun m : ℤ ↦ ‖y m • unitVec (p := p) (q := q) (r := r) hpq m‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hy1.mul_right ‖unitVec (p := p) (q := q) (r := r) hpq 0‖)
        rw [norm_smul, Real.norm_eq_abs, norm_unitVec_eq hpq m]
      calc ‖∑' m : ℤ, y m • unitVec (p := p) (q := q) (r := r) hpq m‖
          ≤ ∑' m : ℤ, ‖y m • unitVec (p := p) (q := q) (r := r) hpq m‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ = ∑' m : ℤ, ‖y m‖ * ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := by
            refine tsum_congr fun m ↦ ?_
            rw [norm_smul, norm_unitVec_eq hpq m]
        _ = (∑' m : ℤ, ‖y m‖) * ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := tsum_mul_right
        _ = ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ * ‖y‖ := by
            rw [mul_comm, (lp.hasSum_norm_one y).tsum_eq])

/-- Coordinate evaluation of `ofLpOne hpq y`. -/
@[simp, grind =]
theorem ofLpOne_apply (hpq : p < q) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    ofLpOne (r := r) hpq y k = y k := rfl

/-- Mapping a coordinate unit vector from $\ell^1(\mathbb{Z})$ via `ofLpOne hpq` yields
`single hpq m c`. -/
@[simp]
theorem ofLpOne_single (hpq : p < q) (m : ℤ) (c : ℝ) :
    ofLpOne (r := r) hpq (lp.single 1 m c) = single hpq m c := by
  ext k; simp [lp.single_apply]

/-- Injectivity of `ofLpOne hpq`. -/
theorem ofLpOne_injective (hpq : p < q) :
    Function.Injective (ofLpOne (p := p) (q := q) (r := r) hpq) := by
  intro y₁ y₂ hy
  ext k
  exact congr_arg (fun z : BourgainMorreySeq p q r ↦ z k) hy

/-- Norm bound `‖ofLpOne hpq y‖ ≤ ‖unitVec hpq 0‖ * ‖y‖`. -/
theorem norm_ofLpOne_apply_le (hpq : p < q) (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖ofLpOne (r := r) hpq y‖ ≤ ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ * ‖y‖ :=
  ContinuousLinearMap.le_of_opNorm_le _
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) y

/-- Exact operator norm of the continuous embedding `ofLpOne hpq`:
$\|\mathrm{ofLpOne}\| = \|e^0\|_{\ell^p_{q, r}}$. -/
theorem norm_ofLpOne_eq (hpq : p < q) :
    ‖ofLpOne (p := p) (q := q) (r := r) hpq‖ = ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
  have hle := (ofLpOne (p := p) (q := q) (r := r) hpq).le_opNorm (lp.single 1 0 (1 : ℝ))
  have hsingle : ‖(lp.single 1 (0 : ℤ) (1 : ℝ) : lp (fun _ : ℤ ↦ ℝ) 1)‖ = 1 := by
    rw [lp.norm_single zero_lt_one, norm_one]
  have himg : ofLpOne (p := p) (q := q) (r := r) hpq (lp.single 1 0 1) = unitVec hpq 0 := by
    ext k; simp [unitVec_apply, Pi.single_apply]
  rwa [hsingle, mul_one, himg] at hle

/-- The continuous embedding `ofLpOne hpq` has dense range in $\ell^p_{q, r}(\mathbb{Z})$
whenever $1 \le p < q \le \infty$ and $1 \le r < \infty$. -/
theorem denseRange_ofLpOne (hpq : p < q) (hr : r ≠ ∞) :
    DenseRange (ofLpOne (p := p) (q := q) (r := r) hpq) := by
  refine Metric.denseRange_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨A, hA⟩ := ((Metric.tendsto_nhds.mp (tendsto_finsetProj hr x) ε hε).and
    (eventually_ge_atTop (∅ : Finset ℤ))).exists
  let y : lp (fun _ : ℤ ↦ ℝ) 1 := ∑ j ∈ A, lp.single 1 j (x j)
  refine ⟨y, ?_⟩
  have hy_eq : ofLpOne (r := r) hpq y = finsetProj A x := by
    rw [map_sum, finsetProj_eq_sum_unitVec hpq A x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofLpOne_single, single_eq_smul_unitVec]
  rw [hy_eq, dist_comm]
  exact hA.1

end BourgainMorreySeq

end LpOneEmbedding

/-! ### Section 3: Continuous embedding `ℓ^p_{q,r}(ℤ) ↪ ℓ^r(ℤ)`, `r ≤ p`, and endpoint `r = 1` -/

section ToLpAndEndpoint

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Every sequence $x \in \ell^p_{q, r}(\mathbb{Z})$ belongs to $\ell^r(\mathbb{Z})$ for all
$1 \le p \le \infty$, $0 \le q \le \infty$, and $1 \le r \le \infty$. -/
theorem memℓp_of_memBourgainMorrey {x : ℤ → ℝ} (hx : MemBourgainMorrey p q r x) : Memℓp x r := by
  have hcomp : Memℓp (fun k : ℤ ↦ dyadicSlice p q x (0, k)) r := by
    have hmem : Memℓp (dyadicSlice p q x) r := (memBourgainMorrey_def p q r x).mp hx
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    rcases eq_or_ne r ∞ with rfl | hr
    · obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hmem
      refine memℓp_infty ⟨C, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hC ⟨(0, k), rfl⟩
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
      rw [memℓp_gen_iff hrpos]
      exact (hmem.summable hrpos).comp_injective fun _ _ h ↦ congr_arg Prod.snd h
  refine hcomp.mono' fun k ↦ ?_
  rw [norm_dyadicSlice_zero_scale x k, Real.norm_eq_abs]

namespace BourgainMorreySeq

/-- Contractive continuous linear embedding
$\ell^p_{q, r}(\mathbb{Z}) \hookrightarrow \ell^r(\mathbb{Z})$ for all $1 \le p \le \infty$,
$0 \le q \le \infty$, and $1 \le r \le \infty$. -/
def toLp : BourgainMorreySeq p q r →L[ℝ] lp (fun _ : ℤ ↦ ℝ) r :=
  LinearMap.mkContinuous
    { toFun x := ⟨⇑x, by exact memℓp_of_memBourgainMorrey x.mem⟩
      map_add' _ _ := by ext k; rfl
      map_smul' _ _ := by ext k; rfl }
    1
    (fun x ↦ by
      rw [one_mul, ← norm_toDyadicLp x]
      let xl : lp (fun _ : ℤ ↦ ℝ) r := ⟨⇑x, memℓp_of_memBourgainMorrey x.mem⟩
      have hmono : ∀ k : ℤ, ‖xl k‖ ≤ ‖toDyadicLp x (0, k)‖ := fun k ↦ by
        change |x k| ≤ ‖dyadicSlice p q ⇑x (0, k)‖
        rw [norm_dyadicSlice_zero_scale]
      rcases eq_or_ne r ∞ with rfl | hr
      · refine lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_
        exact (hmono k).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (toDyadicLp x) (0, k))
      · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
        have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
        refine lp.norm_le_of_forall_sum_le hrpos (norm_nonneg _) fun s ↦ ?_
        have hs : (∑ k ∈ s, ‖xl k‖ ^ r.toReal) ≤ ∑ k ∈ s, ‖toDyadicLp x (0, k)‖ ^ r.toReal :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hmono k) hrpos.le
        refine hs.trans ?_
        let f : ℤ ↪ ℕ × ℤ := ⟨fun k ↦ (0, k), fun _ _ h ↦ congr_arg Prod.snd h⟩
        have hmap : (∑ k ∈ s, ‖toDyadicLp x (0, k)‖ ^ r.toReal) =
            ∑ jk ∈ s.map f, ‖toDyadicLp x jk‖ ^ r.toReal := by
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        exact lp.sum_rpow_le_norm_rpow hrpos (toDyadicLp x) (s.map f))

/-- Coordinate evaluation of `toLp x`. -/
@[simp, grind =]
theorem toLp_apply (x : BourgainMorreySeq p q r) (k : ℤ) : toLp x k = x k := rfl

/-- Mapping a canonical unit vector through `toLp` yields `lp.single r k 1`. -/
@[simp]
theorem toLp_unitVec (hpq : p < q) (k : ℤ) :
    toLp (unitVec (p := p) (q := q) (r := r) hpq k) = lp.single r k 1 := by
  ext l; simp [lp.single_apply, Pi.single_apply]

/-- Injectivity of `toLp`. -/
theorem toLp_injective : Function.Injective (toLp (p := p) (q := q) (r := r)) := by
  intro x y hxy; ext k; exact congr_arg (fun z : lp (fun _ : ℤ ↦ ℝ) r ↦ z k) hxy

/-- Norm contraction `‖toLp x‖ ≤ ‖x‖`. -/
theorem norm_toLp_apply_le (x : BourgainMorreySeq p q r) : ‖toLp x‖ ≤ ‖x‖ := by
  simpa using (toLp (p := p) (q := q) (r := r)).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg x))

/-- Operator norm bound `‖toLp‖ ≤ 1`. -/
theorem norm_toLp_le : ‖(toLp : BourgainMorreySeq p q r →L[ℝ] lp (fun _ : ℤ ↦ ℝ) r)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Density of $\ell^p_{q, r}(\mathbb{Z})$ inside $\ell^r(\mathbb{Z})$ whenever
$1 \le p < q \le \infty$ and $1 \le r < \infty$. -/
theorem denseRange_toLp (hpq : p < q) (hr : r ≠ ∞) :
    DenseRange (toLp (p := p) (q := q) (r := r)) := by
  refine Metric.denseRange_iff.mpr fun y ε hε ↦ ?_
  have hhas := lp.hasSum_single hr y
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hhas ε hε).exists
  refine ⟨∑ i ∈ s, y i • unitVec hpq i, ?_⟩
  have hsum_eq : toLp (∑ i ∈ s, y i • unitVec (p := p) (q := q) (r := r) hpq i) =
      ∑ i ∈ s, lp.single r i (y i) := by
    ext k
    have hlhs : (toLp (∑ i ∈ s, y i • unitVec (p := p) (q := q) (r := r) hpq i)) k =
        ∑ i ∈ s, (y i • unitVec (p := p) (q := q) (r := r) hpq i) k := by
      rw [toLp_apply, sum_apply]
    have hrhs : (∑ i ∈ s, lp.single r i (y i)) k = ∑ i ∈ s, lp.single r i (y i) k := by
      rw [lp.coeFn_sum, Finset.sum_apply]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, unitVec_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [dist_comm, dist_eq_norm, hsum_eq]
  simpa [dist_eq_norm] using hs

end BourgainMorreySeq

private theorem norm_dyadicSlice_rpow_le_sum_rpow (hp : p ≠ ∞) (hrp : r ≤ p) (x : ℤ → ℝ)
    (jk : ℕ × ℤ) :
    ‖dyadicSlice p q x jk‖ ^ r.toReal ≤
      ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ jk.1 *
        ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top hp hrp
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let xr : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) r := ⟨fun l ↦ x l.1, Memℓp.all _⟩
  let xp : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p := ⟨fun l ↦ x l.1, Memℓp.all _⟩
  have hlp : ‖xp‖ ≤ ‖xr‖ := lp.norm_le_norm_of_exponent_le hr0 hrp fun _ ↦ rfl
  have hxp_rpow : ‖xp‖ ^ r.toReal ≤ ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by
    have hpow := Real.rpow_le_rpow (norm_nonneg xp) hlp hrpos.le
    rw [lp.norm_rpow_eq_tsum hrpos, tsum_fintype] at hpow
    have hsum_eq : (∑ l : dyadicInterval jk.1 jk.2, ‖xr l‖ ^ r.toReal) =
        ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ r.toReal := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2)
        (f := fun l ↦ |x l| ^ r.toReal)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change |x l.1| ^ r.toReal = |x l.1| ^ r.toReal
      rfl
    exact hsum_eq ▸ hpow
  have hxp_eq : ‖xp‖ = (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (1 / p.toReal) := by
    rw [lp.norm_eq_tsum_rpow hppos, tsum_fintype]
    congr 1
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2)
      (f := fun l ↦ |x l| ^ p.toReal)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change |x l.1| ^ p.toReal = |x l.1| ^ p.toReal
    rfl
  rw [norm_dyadicSlice_rpow_eq hp x jk, card_dyadicInterval, Nat.cast_pow, Nat.cast_two,
    two_pow_rpow_eq, div_eq_mul_one_div, mul_comm (r.toReal) (1 / p.toReal),
    Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← hxp_eq]
  exact mul_le_mul_of_nonneg_left hxp_rpow (by positivity)

/-- When $1 \le r \le p < q \le \infty$, membership in $\ell^p_{q, r}(\mathbb{Z})$ is equivalent
to membership in $\ell^r(\mathbb{Z})$, with the explicit norm bound
$\|x\|_{\ell^p_{q, r}} \le (1 - 2^{r(1/q - 1/p)})^{-1/r} \|x\|_{\ell^r}$. -/
theorem memBourgainMorrey_iff_memℓp_of_le (hrp : r ≤ p) (hpq : p < q) (hr : r ≠ ∞)
    {x : ℤ → ℝ} : MemBourgainMorrey p q r x ↔ Memℓp x r := by
  refine ⟨fun hx ↦ memℓp_of_memBourgainMorrey hx, fun hx ↦ ?_⟩
  have hp : p ≠ ∞ := hpq.ne_top
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hexp : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hratio_lt : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_pos_of_neg hrpos hexp)
  have hxsum : Summable fun l : ℤ ↦ |x l| ^ r.toReal := by
    simpa [Real.norm_eq_abs] using hx.summable hrpos
  let c : ℝ := (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))
  have hc_nn : 0 ≤ c := by positivity
  have hc_lt : c < 1 := hratio_lt
  let f : ℕ × ℤ → ℝ := fun jk ↦ ‖dyadicSlice p q x jk‖ ^ r.toReal
  have hf_nn : ∀ jk, 0 ≤ f jk := fun jk ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hf_le : ∀ j k, f (j, k) ≤ c ^ j * ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
    fun j k ↦ norm_dyadicSlice_rpow_le_sum_rpow hp hrp x (j, k)
  have hk_sum : ∀ j : ℕ, Summable fun k : ℤ ↦ ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
    fun j ↦ (summable_sum_dyadicInterval_iff (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j).mpr
      hxsum
  have hk_summable : ∀ j : ℕ, Summable fun k : ℤ ↦ f (j, k) := fun j ↦
    Summable.of_nonneg_of_le (fun k ↦ hf_nn (j, k)) (hf_le j) ((hk_sum j).mul_left (c ^ j))
  have hrow : ∀ j : ℕ, (∑' k : ℤ, f (j, k)) ≤ c ^ j * ∑' l : ℤ, |x l| ^ r.toReal := fun j ↦
    (Summable.tsum_le_tsum (hf_le j) (hk_summable j) ((hk_sum j).mul_left (c ^ j))).trans_eq
      (by rw [tsum_mul_left, tsum_sum_dyadicInterval (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j])
  have hgeom : Summable fun j : ℕ ↦ c ^ j * ∑' l : ℤ, |x l| ^ r.toReal :=
    (summable_geometric_of_lt_one hc_nn hc_lt).mul_right _
  have houter : Summable fun j : ℕ ↦ ∑' k : ℤ, f (j, k) :=
    Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ hf_nn (j, k)) hrow hgeom
  have hprod : Summable f := (summable_prod_of_nonneg hf_nn).mpr ⟨hk_summable, houter⟩
  exact (memBourgainMorrey_def p q r x).mpr ((memℓp_gen_iff hrpos).mpr hprod)

/-- Quantitative norm bound when $1 \le r \le p < q \le \infty$:
$\|x\|_{\ell^p_{q, r}} \le (1 - 2^{r(1/q - 1/p)})^{-1/r} \|x\|_{\ell^r}$. -/
theorem norm_le_const_mul_norm_toLp_of_le (hrp : r ≤ p) (hpq : p < q) (hr : r ≠ ∞)
    (x : BourgainMorreySeq p q r) :
    ‖x‖ ≤ (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ (-1 / r.toReal) *
      ‖BourgainMorreySeq.toLp x‖ := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hexp : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hratio_lt : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_pos_of_neg hrpos hexp)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) := sub_pos.mpr hratio_lt
  have hxsum : Summable fun l : ℤ ↦ |x l| ^ r.toReal := by
    simpa [Real.norm_eq_abs] using (lp.memℓp (BourgainMorreySeq.toLp x)).summable hrpos
  have hrpow_x : ∑' l : ℤ, |x l| ^ r.toReal = ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
    rw [lp.norm_rpow_eq_tsum hrpos]
    exact tsum_congr fun l ↦ by simp [Real.norm_eq_abs]
  have hsum_all : Summable fun jk : ℕ × ℤ ↦ ‖dyadicSlice p q ⇑x jk‖ ^ r.toReal :=
    (lp.memℓp (BourgainMorreySeq.toDyadicLp x)).summable hrpos
  have htsum_bound : ∑' jk : ℕ × ℤ, ‖dyadicSlice p q ⇑x jk‖ ^ r.toReal ≤
      (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))⁻¹ *
        ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
    rw [hsum_all.tsum_prod' fun j ↦ hsum_all.prod_factor j]
    have hj_le : ∀ j : ℕ, (∑' k : ℤ, ‖dyadicSlice p q ⇑x (j, k)‖ ^ r.toReal) ≤
        ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j *
          ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
      intro j
      have hk_sum : Summable fun k : ℤ ↦ ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
        (summable_sum_dyadicInterval_iff (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j).mpr hxsum
      calc ∑' k : ℤ, ‖dyadicSlice p q ⇑x (j, k)‖ ^ r.toReal
          ≤ ∑' k : ℤ, ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j *
              ∑ l ∈ dyadicInterval j k, |x l| ^ r.toReal :=
            Summable.tsum_le_tsum (fun k ↦ norm_dyadicSlice_rpow_le_sum_rpow hp hrp ⇑x (j, k))
              (hsum_all.prod_factor j) (hk_sum.mul_left _)
        _ = ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j *
              ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
            rw [tsum_mul_left,
              tsum_sum_dyadicInterval (fun l ↦ Real.rpow_nonneg (abs_nonneg _) _) j, hrpow_x]
    have hgeom := (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_right
      (‖BourgainMorreySeq.toLp x‖ ^ r.toReal)
    calc ∑' j : ℕ, ∑' k : ℤ, ‖dyadicSlice p q ⇑x (j, k)‖ ^ r.toReal
        ≤ ∑' j : ℕ, ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j *
            ‖BourgainMorreySeq.toLp x‖ ^ r.toReal :=
          Summable.tsum_le_tsum hj_le hsum_all.prod hgeom
      _ = (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))⁻¹ *
            ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hratio_lt]
  have hC : 0 ≤ (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ (-1 / r.toReal) *
      ‖BourgainMorreySeq.toLp x‖ := by positivity
  rw [← Real.rpow_le_rpow_iff (norm_nonneg x) hC hrpos, ← BourgainMorreySeq.norm_toDyadicLp x,
    lp.norm_rpow_eq_tsum hrpos]
  refine htsum_bound.trans_eq ?_
  have hrhs_eq :
      ((1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ (-1 / r.toReal) *
          ‖BourgainMorreySeq.toLp x‖) ^ r.toReal =
        (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)))⁻¹ *
          ‖BourgainMorreySeq.toLp x‖ ^ r.toReal := by
    let a : ℝ := 1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))
    let b : ℝ := ‖BourgainMorreySeq.toLp x‖
    change (a ^ (-1 / r.toReal) * b) ^ r.toReal = a⁻¹ * b ^ r.toReal
    rw [Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) (norm_nonneg _),
      ← Real.rpow_mul hsub_pos.le,
      show (-1 / r.toReal) * r.toReal = -1 by field_simp,
      Real.rpow_neg_one]
  exact hrhs_eq.symm

/-- At the endpoint $r = 1$, membership in $\ell^p_{q, 1}(\mathbb{Z})$ coincides with membership in
$\ell^1(\mathbb{Z})$ whenever $1 \le p < q \le \infty$. -/
theorem memBourgainMorrey_one_iff (hpq : p < q) {x : ℤ → ℝ} :
    MemBourgainMorrey p q 1 x ↔ Memℓp x 1 :=
  ⟨fun hx ↦ memℓp_of_memBourgainMorrey hx, fun hx ↦ memBourgainMorrey_of_memℓp_one hpq hx⟩

namespace BourgainMorreySeq

/-- Continuous linear isomorphism $\ell^p_{q, 1}(\mathbb{Z}) \simeq_L \ell^1(\mathbb{Z})$ at
the endpoint $r = 1$ for $1 \le p < q \le \infty$. -/
def equivLpOne (hpq : p < q) : BourgainMorreySeq p q 1 ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  ContinuousLinearEquiv.equivOfInverse
    (toLp (p := p) (q := q) (r := 1))
    (ofLpOne (p := p) (q := q) (r := 1) hpq)
    (fun x ↦ by ext k; rfl)
    (fun y ↦ by ext k; rfl)

/-- Coordinate evaluation of `equivLpOne hpq x`. -/
@[simp, grind =]
theorem equivLpOne_apply (hpq : p < q) (x : BourgainMorreySeq p q 1) (k : ℤ) :
    equivLpOne hpq x k = x k := rfl

/-- Coordinate evaluation of `(equivLpOne hpq).symm y`. -/
@[simp, grind =]
theorem equivLpOne_symm_apply (hpq : p < q) (y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    (equivLpOne hpq).symm y k = y k := rfl

/-- Continuous linear isomorphism identifying the continuous dual $(\ell^p_{q, 1}(\mathbb{Z}))^*$
with $\ell^\infty(\mathbb{Z})$ for $1 \le p < q \le \infty$. -/
def dualEquivLpInfty (hpq : p < q) :
    StrongDual ℝ (BourgainMorreySeq p q 1) ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) ∞ :=
  let precompEquiv :
      StrongDual ℝ (BourgainMorreySeq p q 1) ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) 1) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.precomp ℝ (equivLpOne hpq).symm.toContinuousLinearMap)
      (ContinuousLinearMap.precomp ℝ (equivLpOne hpq).toContinuousLinearMap)
      (fun f ↦ by ext x; rfl)
      (fun g ↦ by ext y; rfl)
  precompEquiv.trans (lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm.toContinuousLinearEquiv

/-- Value of `dualEquivLpInfty hpq f` at coordinate `k` is `f (unitVec hpq k)`. -/
@[simp, grind =]
theorem dualEquivLpInfty_apply (hpq : p < q) (f : StrongDual ℝ (BourgainMorreySeq p q 1))
    (k : ℤ) :
    dualEquivLpInfty hpq f k = f (unitVec hpq k) := by
  change (lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm
      (f.comp (equivLpOne hpq).symm.toContinuousLinearMap) k = f (unitVec hpq k)
  rw [lp.dualEquiv_symm_apply]
  exact congr_arg f (by ext l; simp [equivLpOne_symm_apply, unitVec_apply, lp.single_apply,
    Pi.single_apply])

end BourgainMorreySeq

end ToLpAndEndpoint

/-! ### Section 4: Strict inclusions (`Examples 4.8 & 4.9`) and Proposition 2.2 -/

section StrictInclusions

/-- Harmonic sequence supported on positive integers: $x(k) = k^{-1}$ for $k \ge 1$ and $0$ for
$k \le 0$. -/
def harmonicPosSeq (k : ℤ) : ℝ :=
  if 1 ≤ k then (k : ℝ)⁻¹ else 0

/-- Explicit unfolding of `harmonicPosSeq`. -/
theorem harmonicPosSeq_def (k : ℤ) :
    harmonicPosSeq k = if 1 ≤ k then (k : ℝ)⁻¹ else 0 := rfl

/-- Evaluation of `harmonicPosSeq` at positive integers. -/
@[simp]
theorem harmonicPosSeq_of_pos {k : ℤ} (hk : 1 ≤ k) : harmonicPosSeq k = (k : ℝ)⁻¹ :=
  ite_eq_left hk

/-- Evaluation of `harmonicPosSeq` at nonpositive integers. -/
@[simp]
theorem harmonicPosSeq_of_nonpos {k : ℤ} (hk : k ≤ 0) : harmonicPosSeq k = 0 :=
  ite_eq_right (by omega)

/-- The sequence `harmonicPosSeq` does not belong to $\ell^1(\mathbb{Z})$. -/
theorem not_memℓp_one_harmonicPosSeq : ¬ Memℓp harmonicPosSeq 1 := by
  intro hmem
  have hsum : Summable fun k : ℤ ↦ |harmonicPosSeq k| := by
    simpa [Real.norm_eq_abs] using hmem.summable (by simp)
  have hcomp : Summable fun n : ℕ ↦ |harmonicPosSeq ((n : ℤ) + 1)| :=
    hsum.comp_injective (fun a b (hab : (a : ℤ) + 1 = b + 1) ↦ by omega)
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    refine hcomp.congr fun n ↦ ?_
    have h1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [harmonicPosSeq_of_pos h1, abs_inv]
    push_cast
    rw [abs_of_nonneg hpos]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by simpa using hnat))

private theorem sum_Ico_one_two_pow_inv_le (j : ℕ) :
    (∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ j), (l : ℝ)⁻¹) ≤ (j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow2 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
    let g : ℕ → ℝ := fun l ↦ (l : ℝ)⁻¹
    have hsplit : (∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ (j + 1)), g l) =
        (∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ j), g l) +
          ∑ l ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g l :=
      (Finset.sum_Ico_consecutive g hpow hpow2).symm
    have hblock : (∑ l ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g l) ≤ 1 := by
      have hle : ∀ l ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g l ≤ g (2 ^ j) := by
        intro l hl
        rw [Finset.mem_Ico] at hl
        exact inv_anti₀ (by positivity) (Nat.cast_le.mpr hl.1)
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by omega,
        nsmul_eq_mul]
      dsimp [g]
      rw [Nat.cast_pow, Nat.cast_two, mul_inv_cancel₀ (by positivity)]
    change (∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ (j + 1)), g l) ≤ ((j + 1 : ℕ) : ℝ)
    rw [hsplit]
    calc (∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ j), g l) +
          (∑ l ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g l)
        ≤ (j : ℝ) + 1 := add_le_add ih hblock
      _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring

private theorem sum_dyadicInterval_zero_harmonicPosSeq_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : ℕ) :
    ∑ l ∈ dyadicInterval j 0, |harmonicPosSeq l| ^ p.toReal ≤ (j : ℝ) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hcast :
      ∑ l ∈ dyadicInterval j 0, |harmonicPosSeq l| ^ p.toReal =
        ∑ l ∈ Finset.Ico (1 : ℕ) (2 ^ j), ((l : ℝ)⁻¹) ^ p.toReal := by
    rw [dyadicInterval_def]
    simp only [mul_zero, zero_add, mul_one]
    have hzero : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j) := by
      rw [Finset.mem_Ico]; exact ⟨le_rfl, by positivity⟩
    rw [← Finset.add_sum_erase _ _ hzero]
    have h0 : |harmonicPosSeq 0| ^ p.toReal = 0 := by
      rw [harmonicPosSeq_of_nonpos le_rfl, abs_zero, Real.zero_rpow (by linarith)]
    rw [h0, zero_add]
    refine Finset.sum_bij (fun l _ ↦ l.toNat) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_Ico] at hl
      rw [Finset.mem_Ico]
      refine ⟨by omega, ?_⟩
      exact_mod_cast (show (l.toNat : ℤ) < (2 : ℤ) ^ j by omega)
    · intro l₁ hl₁ l₂ hl₂ h
      rw [Finset.mem_erase, Finset.mem_Ico] at hl₁ hl₂
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ℤ), Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, ?_⟩⟩,
        Int.toNat_natCast n⟩
      exact_mod_cast hn.2
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_Ico] at hl
      have hlpos : (1 : ℤ) ≤ l := by omega
      have hlnn : 0 ≤ l := by omega
      rw [harmonicPosSeq_of_pos hlpos, abs_of_nonneg (by positivity)]
      congr 2
      exact_mod_cast (Int.toNat_of_nonneg hlnn).symm
  rw [hcast]
  refine (Finset.sum_le_sum fun l hl ↦ ?_).trans (sum_Ico_one_two_pow_inv_le j)
  rw [Finset.mem_Ico] at hl
  have hlinv1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hl.1)
  have hlinv_pos : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hl.1)
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hlinv_pos hlinv1 hp1

private theorem sum_dyadicInterval_pos_harmonicPosSeq_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    ∑ l ∈ dyadicInterval j k, |harmonicPosSeq l| ^ p.toReal ≤
      (2 : ℝ) ^ (j : ℝ) * (((2 : ℝ) ^ (j : ℝ) * (k : ℝ)) ^ (-p.toReal)) := by
  have hppos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hk_pos : (0 : ℝ) < k := Int.cast_pos.mpr (by omega)
  have h2jk_pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℝ) * (k : ℝ) := by positivity
  have hle : ∀ l ∈ dyadicInterval j k,
      |harmonicPosSeq l| ^ p.toReal ≤ ((2 : ℝ) ^ (j : ℝ) * (k : ℝ)) ^ (-p.toReal) := by
    intro l hl
    rw [mem_dyadicInterval] at hl
    have hl_ge : (2 : ℝ) ^ (j : ℝ) * (k : ℝ) ≤ (l : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hl.1
    have hl1 : 1 ≤ l := by
      have h2j : (1 : ℤ) ≤ (2 : ℤ) ^ j := by
        exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
      nlinarith
    rw [harmonicPosSeq_of_pos hl1, abs_of_nonneg (by positivity), ← Real.rpow_neg_one,
      ← Real.rpow_mul (by positivity), neg_one_mul]
    exact Real.rpow_le_rpow_of_nonpos h2jk_pos hl_ge (neg_nonpos.mpr hppos.le)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two,
    Real.rpow_natCast]

/-- The harmonic sequence `harmonicPosSeq` belongs to $\ell^p_{q, r}(\mathbb{Z})$ whenever
$1 \le p < q < \infty$ and $1 < r < \infty$. -/
theorem memBourgainMorrey_harmonicPosSeq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    MemBourgainMorrey p q r harmonicPosSeq := by
  have hp : p ≠ ∞ := hpq.ne_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hr_gt1 : 1 < r.toReal := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr).mpr hr₁
  have hq_gt1 : 1 < q.toReal := by
    have hp_lt_q : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp hq).mpr hpq
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    linarith
  have hq_exp_neg : r.toReal * (q⁻¹.toReal - 1) < 0 := by
    refine mul_neg_of_pos_of_neg hrpos ?_
    rw [sub_neg, ENNReal.toReal_inv]
    exact inv_lt_one_of_one_lt₀ hq_gt1
  have hbase_lt1 : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq_exp_neg
  have hexp_lt1 : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (mul_neg_of_pos_of_neg hrpos (inv_toReal_sub_inv_toReal_neg hpq))
  let F : ℕ × ℤ → ℝ := fun jk ↦
    ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
      (∑ l ∈ dyadicInterval jk.1 jk.2, |harmonicPosSeq l| ^ p.toReal) ^ (r.toReal / p.toReal)
  have hF_nonneg : ∀ jk : ℕ × ℤ, 0 ≤ F jk := fun jk ↦ by
    dsimp [F]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  rw [memBourgainMorrey_iff_summable hp hr, summable_prod_of_nonneg hF_nonneg]
  have hF_nonpos : ∀ j : ℕ, ∀ k : ℤ, k < 0 → F (j, k) = 0 := by
    intro j k hk
    have hsum0 : ∑ l ∈ dyadicInterval j k, |harmonicPosSeq l| ^ p.toReal = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [mem_dyadicInterval] at hl
      have h2jk_nonpos : (2 : ℤ) ^ j * (k + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      have hl0 : l ≤ 0 := by omega
      rw [harmonicPosSeq_of_nonpos hl0, abs_zero, Real.zero_rpow hppos.ne']
    dsimp [F]
    rw [hsum0, Real.zero_rpow (div_pos hrpos hppos).ne', mul_zero]
  have hF_zero : ∀ j : ℕ,
      F (j, 0) ≤ (j : ℝ) ^ (r.toReal / p.toReal) *
        ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j := by
    intro j
    dsimp [F]
    rw [card_dyadicInterval, Nat.cast_pow, Nat.cast_two, two_pow_rpow_eq, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_dyadicInterval_zero_harmonicPosSeq_le hp j) (div_pos hrpos hppos).le
  have hF_pos : ∀ j : ℕ, ∀ k : ℤ, 1 ≤ k →
      F (j, k) ≤ ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1))) ^ j * (k : ℝ) ^ (-r.toReal) := by
    intro j k hk
    dsimp [F]
    have hk_pos : (0 : ℝ) < k := Int.cast_pos.mpr (by omega)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℝ) := by positivity
    have hinner := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_dyadicInterval_pos_harmonicPosSeq_le hp j hk) (div_pos hrpos hppos).le
    have hinner_eq :
        ((2 : ℝ) ^ (j : ℝ) * (((2 : ℝ) ^ (j : ℝ) * (k : ℝ)) ^ (-p.toReal))) ^
            (r.toReal / p.toReal) =
          ((2 : ℝ) ^ (r.toReal * (p⁻¹.toReal - 1))) ^ j * (k : ℝ) ^ (-r.toReal) := by
      rw [Real.mul_rpow h2j_pos.le (Real.rpow_nonneg (mul_pos h2j_pos hk_pos).le _),
        ← Real.rpow_mul (mul_pos h2j_pos hk_pos).le,
        show (-p.toReal) * (r.toReal / p.toReal) = -r.toReal by field_simp,
        Real.mul_rpow h2j_pos.le hk_pos.le,
        ← mul_assoc,
        ← Real.rpow_add h2j_pos]
      congr 1
      have h2r : ((2 : ℝ) ^ (j : ℝ)) ^ (r.toReal / p.toReal + -r.toReal) =
          (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (p⁻¹.toReal - 1))) := by
        rw [← Real.rpow_mul two_pos.le]
        congr 1
        rw [ENNReal.toReal_inv]
        field_simp
        ring
      rw [h2r, ← Real.rpow_natCast ((2 : ℝ) ^ (r.toReal * (p⁻¹.toReal - 1))) j,
        ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    calc ((dyadicInterval j k).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |harmonicPosSeq l| ^ p.toReal) ^ (r.toReal / p.toReal)
        ≤ ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j *
            (((2 : ℝ) ^ (j : ℝ) * (((2 : ℝ) ^ (j : ℝ) * (k : ℝ)) ^ (-p.toReal))) ^
              (r.toReal / p.toReal)) := by
          rw [card_dyadicInterval, Nat.cast_pow, Nat.cast_two, two_pow_rpow_eq]
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((2 : ℝ) ^ (r.toReal * (p⁻¹.toReal - 1))) ^ j * (k : ℝ) ^ (-r.toReal) *
            ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j := by
          rw [hinner_eq]; ring
      _ = ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1))) ^ j * (k : ℝ) ^ (-r.toReal) := by
          rw [mul_right_comm, ← mul_pow]
          congr 2
          rw [← Real.rpow_add two_pos]
          congr 1
          rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
          ring
  have hzeta_nat : Summable fun n : ℕ ↦ ((n : ℝ) ^ (-r.toReal)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hzeta_int : Summable fun k : ℤ ↦ if 1 ≤ k then (k : ℝ) ^ (-r.toReal) else 0 := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hzeta_nat.congr fun n ↦ ?_
      by_cases hn : 1 ≤ (n : ℤ)
      · simp [hn]
      · obtain rfl : n = 0 := by omega
        simp [Real.zero_rpow (neg_ne_zero.mpr hrpos.ne')]
    · refine summable_zero.congr fun n ↦ ?_
      by_cases hn : 1 ≤ (-((n : ℤ)))
      · omega
      · simp [hn]
  have hF_maj : ∀ j : ℕ, ∀ k : ℤ,
      F (j, k) ≤ (if k = 0 then (j : ℝ) ^ (r.toReal / p.toReal) *
          ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j else 0) +
        ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1))) ^ j *
          (if 1 ≤ k then (k : ℝ) ^ (-r.toReal) else 0) := by
    intro j k
    by_cases hk0 : k = 0
    · subst hk0; simp only [ite_true, show ¬(1 : ℤ) ≤ 0 by omega, ite_false, mul_zero, add_zero]
      exact hF_zero j
    · by_cases hk1 : 1 ≤ k
      · simp only [hk0, ite_false, hk1, ite_true, zero_add]
        exact hF_pos j k hk1
      · have hkneg : k < 0 := by omega
        simp only [hk0, ite_false, hk1, mul_zero, add_zero]
        rw [hF_nonpos j k hkneg]
  have hk_summable : ∀ j : ℕ, Summable fun k : ℤ ↦ F (j, k) := by
    intro j
    refine Summable.of_nonneg_of_le (fun k ↦ hF_nonneg (j, k)) (fun k ↦ hF_maj j k) ?_
    refine Summable.add ?_ (hzeta_int.mul_left _)
    exact (hasSum_ite_eq (0 : ℤ) ((j : ℝ) ^ (r.toReal / p.toReal) *
      ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j)).summable
  refine ⟨hk_summable, ?_⟩
  have htsum_le : ∀ j : ℕ, (∑' k : ℤ, F (j, k)) ≤
      (j : ℝ) ^ (r.toReal / p.toReal) *
        ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j +
        ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1))) ^ j *
          ∑' k : ℤ, if 1 ≤ k then (k : ℝ) ^ (-r.toReal) else 0 := by
    intro j
    let cj : ℝ := (j : ℝ) ^ (r.toReal / p.toReal) *
      ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j
    have h0 : Summable fun k : ℤ ↦ if k = 0 then cj else 0 :=
      (hasSum_ite_eq (0 : ℤ) cj).summable
    have h1 := hzeta_int.mul_left (((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - 1))) ^ j)
    refine (Summable.tsum_le_tsum (fun k ↦ hF_maj j k) (hk_summable j) (h0.add h1)).trans_eq ?_
    rw [Summable.tsum_add h0 h1, tsum_mul_left]
    congr 1
    exact (hasSum_ite_eq (0 : ℤ) cj).tsum_eq
  refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ hF_nonneg (j, k)) htsum_le ?_
  refine Summable.add ?_ ((summable_geometric_of_lt_one (by positivity) hbase_lt1).mul_right _)
  let M : ℕ := Nat.ceil (r.toReal / p.toReal)
  have hM : r.toReal / p.toReal ≤ (M : ℝ) := Nat.le_ceil _
  have hgeom_pow : Summable fun j : ℕ ↦
      (j : ℝ) ^ M * ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j := by
    refine summable_pow_mul_geometric_of_norm_lt_one M ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hexp_lt1
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hgeom_pow
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [Real.zero_rpow (div_pos hrpos hppos).ne']
  · have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj0)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hM

/-- Strict inclusion $\ell^1(\mathbb{Z}) \subsetneq \ell^p_{q, r}(\mathbb{Z})$ whenever
$1 \le p < q < \infty$ and $1 < r < \infty$. -/
theorem exists_memBourgainMorrey_not_memℓp_one {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    ∃ x : ℤ → ℝ, MemBourgainMorrey p q r x ∧ ¬ Memℓp x 1 :=
  ⟨harmonicPosSeq, memBourgainMorrey_harmonicPosSeq hpq hq hr₁ hr, not_memℓp_one_harmonicPosSeq⟩

/-- Symmetric power sequence $x_s(k) = |k|^{-1/s}$ for $k \ne 0$ and $x_s(0) = 0$. -/
def symmPowerSeq (s : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else (|k| : ℝ) ^ (-1 / s)

/-- Explicit unfolding of `symmPowerSeq`. -/
theorem symmPowerSeq_def (s : ℝ) (k : ℤ) :
    symmPowerSeq s k = if k = 0 then 0 else (|k| : ℝ) ^ (-1 / s) := rfl

/-- Evaluation of `symmPowerSeq s` at $0$. -/
@[simp]
theorem symmPowerSeq_zero (s : ℝ) : symmPowerSeq s 0 = 0 := ite_eq_left rfl

/-- Evaluation of `symmPowerSeq s` at nonzero integers. -/
theorem symmPowerSeq_of_ne {s : ℝ} {k : ℤ} (hk : k ≠ 0) :
    symmPowerSeq s k = (|k| : ℝ) ^ (-1 / s) := ite_eq_right hk

/-- For $s < r < \infty$, the symmetric power sequence `symmPowerSeq s` belongs to
$\ell^r(\mathbb{Z})$. -/
theorem memℓp_symmPowerSeq {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) {s : ℝ} (hs0 : 0 < s)
    (hsr : s < r.toReal) : Memℓp (symmPowerSeq s) r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  rw [memℓp_gen_iff hrpos]
  have hlt : 1 < r.toReal / s := (one_lt_div hs0).mpr hsr
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_abs_int_rpow hlt)
  by_cases hk : k = 0
  · subst hk
    simp only [symmPowerSeq_zero, norm_zero, Real.zero_rpow hrpos.ne']
    exact Real.rpow_nonneg (abs_nonneg _) _
  · rw [symmPowerSeq_of_ne hk, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    have hpow_eq : (-1 / s) * r.toReal = -(r.toReal / s) := by ring
    have habs : (|k| : ℝ) = |(k : ℝ)| := by rfl
    rw [hpow_eq, habs]

private theorem symmPowerSeq_dyadic_term_lower {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hr : r ≠ ∞) (hpq : p < q) {s : ℝ} (hqs : q.toReal ≤ s)
    (j : ℕ) :
    (2 : ℝ) ^ (-r.toReal / s) ≤
      ((dyadicInterval j 1).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ dyadicInterval j 1, |symmPowerSeq s l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le ((Fact.out : 1 ≤ p).trans hpq.le)).ne'
  have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hspos : 0 < s := hqpos.trans_le hqs
  have hlow : ∀ l ∈ dyadicInterval j 1,
      ((2 : ℝ) ^ (j + 1 : ℕ)) ^ (-p.toReal / s) ≤ |symmPowerSeq s l| ^ p.toReal := by
    intro l hl
    rw [mem_dyadicInterval] at hl
    have hl_pos : (0 : ℤ) < l := by
      have h2j : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
      omega
    have hl_abs : |(l : ℝ)| ≤ (2 : ℝ) ^ (j + 1 : ℕ) := by
      rw [abs_of_pos (Int.cast_pos.mpr hl_pos)]
      have hlt : l ≤ (2 : ℤ) ^ (j + 1) := by
        have : (2 : ℤ) ^ j * (1 + 1) = (2 : ℤ) ^ (j + 1) := by ring
        omega
      exact_mod_cast hlt
    rw [symmPowerSeq_of_ne hl_pos.ne', abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    have hexp_eq : (-1 / s) * p.toReal = -p.toReal / s := by ring
    have habs : (|l| : ℝ) = |(l : ℝ)| := by rfl
    rw [hexp_eq, habs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hl_abs
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hppos.le) hspos.le)
  have hsum_low :
      (2 : ℝ) ^ (-p.toReal / s) * (2 : ℝ) ^ ((j : ℝ) * (1 - p.toReal / s)) ≤
        ∑ l ∈ dyadicInterval j 1, |symmPowerSeq s l| ^ p.toReal := by
    calc (2 : ℝ) ^ (-p.toReal / s) * (2 : ℝ) ^ ((j : ℝ) * (1 - p.toReal / s))
        = (2 : ℝ) ^ ((j : ℝ) * (1 - p.toReal / s)) * (2 : ℝ) ^ (-p.toReal / s) := mul_comm _ _
      _ = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ (-p.toReal / s) := by
          rw [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1
          ring
      _ = ((2 : ℝ) ^ (j : ℕ)) * (((2 : ℝ) ^ (j + 1 : ℕ)) ^ (-p.toReal / s)) := by
          rw [Real.rpow_natCast, ← Real.rpow_natCast 2 (j + 1), Nat.cast_add, Nat.cast_one]
      _ = ∑ _ ∈ dyadicInterval j 1, ((2 : ℝ) ^ (j + 1 : ℕ)) ^ (-p.toReal / s) := by
          rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]
      _ ≤ ∑ l ∈ dyadicInterval j 1, |symmPowerSeq s l| ^ p.toReal :=
          Finset.sum_le_sum hlow
  have houter := Real.rpow_le_rpow (by positivity) hsum_low (div_pos hrpos hppos).le
  have houter_eq :
      ((2 : ℝ) ^ (-p.toReal / s) * (2 : ℝ) ^ ((j : ℝ) * (1 - p.toReal / s))) ^
          (r.toReal / p.toReal) =
        (2 : ℝ) ^ (-r.toReal / s) *
          (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (p⁻¹.toReal - s⁻¹))) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      show (-p.toReal / s) * (r.toReal / p.toReal) = -r.toReal / s by field_simp,
      ENNReal.toReal_inv]
    congr 2
    field_simp
  rw [houter_eq] at houter
  have hcard_eq :
      ((dyadicInterval j 1).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) =
        (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) := by
    rw [card_dyadicInterval, Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le]
  rw [hcard_eq]
  calc (2 : ℝ) ^ (-r.toReal / s)
      ≤ (2 : ℝ) ^ (-r.toReal / s) *
          (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (q⁻¹.toReal - s⁻¹))) := by
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_rpow one_le_two ?_)
        refine mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hrpos.le ?_)
        rw [ENNReal.toReal_inv, sub_nonneg]
        exact inv_anti₀ hqpos hqs
    _ = (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) *
          ((2 : ℝ) ^ (-r.toReal / s) *
            (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (p⁻¹.toReal - s⁻¹)))) := by
        rw [mul_left_comm ((2 : ℝ) ^ ((j : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))))
          ((2 : ℝ) ^ (-r.toReal / s)) _]
        congr 1
        rw [← Real.rpow_add two_pos]
        congr 1
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
        ring
    _ ≤ (2 : ℝ) ^ ((j : ℝ) * (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) *
          (∑ l ∈ dyadicInterval j 1, |symmPowerSeq s l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
        mul_le_mul_of_nonneg_left houter (by positivity)

/-- For $1 \le p < q < \infty$, $1 \le r < \infty$, and $q \le s < r$, the symmetric power
sequence `symmPowerSeq s` does not belong to $\ell^p_{q, r}(\mathbb{Z})$. -/
theorem not_memBourgainMorrey_symmPowerSeq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (hq : q ≠ ∞) (hr : r ≠ ∞) {s : ℝ} (hqs : q.toReal ≤ s) :
    ¬ MemBourgainMorrey p q r (symmPowerSeq s) := by
  intro hmem
  have hp : p ≠ ∞ := hpq.ne_top
  let term : ℕ × ℤ → ℝ := fun jk ↦
    ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
      (∑ l ∈ dyadicInterval jk.1 jk.2, |symmPowerSeq s l| ^ p.toReal) ^ (r.toReal / p.toReal)
  have hsum : Summable term := (memBourgainMorrey_iff_summable hp hr).mp hmem
  have hj_sum : Summable fun j : ℕ ↦ term (j, 1) :=
    hsum.comp_injective fun _ _ h ↦ congr_arg Prod.fst h
  have htend := hj_sum.tendsto_atTop_zero
  have hge := ge_of_tendsto htend
    (Eventually.of_forall (symmPowerSeq_dyadic_term_lower hp hq hr hpq hqs))
  exact not_lt_of_ge hge (Real.rpow_pos_of_pos two_pos _)

/-- Strict inclusion $\ell^p_{q, r}(\mathbb{Z}) \subsetneq \ell^r(\mathbb{Z})$ whenever
$1 \le p < q < r < \infty$. -/
theorem exists_memℓp_not_memBourgainMorrey {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (hqr : q < r) (hr : r ≠ ∞) :
    ∃ x : ℤ → ℝ, Memℓp x r ∧ ¬ MemBourgainMorrey p q r x := by
  have hq : q ≠ ∞ := hqr.ne_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le ((Fact.out : 1 ≤ p).trans hpq.le)).ne'
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hqr_real : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal hq hr).mpr hqr
  exact ⟨symmPowerSeq q.toReal, memℓp_symmPowerSeq hr hqpos hqr_real,
    not_memBourgainMorrey_symmPowerSeq hpq hq hr le_rfl⟩

/-- Summary packaging the continuous embeddings, endpoint equality, and strict inclusions across
$\ell^1(\mathbb{Z})$, $\ell^p_{q, r}(\mathbb{Z})$, and $\ell^r(\mathbb{Z})$ for
$1 \le p < q < \infty$. -/
theorem embeddings_and_strict_inclusions {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p < q) (hq : q ≠ ∞) (hr : r ≠ ∞) :
    (Function.Injective (BourgainMorreySeq.ofLpOne (p := p) (q := q) (r := r) hpq) ∧
        Function.Injective (BourgainMorreySeq.toLp (p := p) (q := q) (r := r))) ∧
      (1 < r → ∃ x : ℤ → ℝ, MemBourgainMorrey p q r x ∧ ¬ Memℓp x 1) ∧
      (q < r → ∃ x : ℤ → ℝ, Memℓp x r ∧ ¬ MemBourgainMorrey p q r x) ∧
      (r = 1 → ∀ x : ℤ → ℝ, MemBourgainMorrey p q r x ↔ Memℓp x 1) :=
  ⟨⟨BourgainMorreySeq.ofLpOne_injective hpq, BourgainMorreySeq.toLp_injective⟩,
    fun hr1 ↦ exists_memBourgainMorrey_not_memℓp_one hpq hq hr1 hr,
    fun hqr ↦ exists_memℓp_not_memBourgainMorrey hpq hqr hr,
    fun hr1 _ ↦ hr1 ▸ memBourgainMorrey_one_iff hpq⟩

end StrictInclusions

/-! ### Section 5: Dual inclusions `ℓ^{r'}(ℤ) ↪ (ℓ^p_{q,r}(ℤ))* ↪ ℓ^∞(ℤ)` -/

namespace BourgainMorreySeq

section DualInclusions

variable {p q r r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']

/-- Continuous linear embedding $\ell^{r'}(\mathbb{Z}) \hookrightarrow
(\ell^p_{q, r}(\mathbb{Z}))^*$ obtained by precomposing the dual pairing on $\ell^r(\mathbb{Z})$
with the contractive embedding `toLp`. -/
def dualFromLpConj (hr : r ≠ ∞) :
    lp (fun _ : ℤ ↦ ℝ) r' →L[ℝ] StrongDual ℝ (BourgainMorreySeq p q r) :=
  (ContinuousLinearMap.precomp ℝ (toLp (p := p) (q := q) (r := r))).comp
    (lp.dualEquiv ℝ ℤ r' r hr).toLinearIsometry.toContinuousLinearMap

/-- Action of `dualFromLpConj hr y` on $x \in \ell^p_{q, r}(\mathbb{Z})$ is the series pairing
$\sum_{k \in \mathbb{Z}} y(k) x(k)$. -/
theorem dualFromLpConj_apply (hr : r ≠ ∞) (y : lp (fun _ : ℤ ↦ ℝ) r')
    (x : BourgainMorreySeq p q r) :
    dualFromLpConj (p := p) (q := q) hr y x = ∑' k : ℤ, y k * x k :=
  lp.dualEquiv_apply hr y (toLp x)

/-- Contractive operator norm bound `‖dualFromLpConj hr‖ ≤ 1`. -/
theorem norm_dualFromLpConj_le (hr : r ≠ ∞) :
    ‖dualFromLpConj (p := p) (q := q) (r' := r') hr‖ ≤ 1 := by
  calc ‖dualFromLpConj (p := p) (q := q) (r' := r') hr‖
      ≤ ‖(ContinuousLinearMap.precomp ℝ (toLp (p := p) (q := q) (r := r)) :
          StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) r) →L[ℝ]
            StrongDual ℝ (BourgainMorreySeq p q r))‖ *
          ‖(lp.dualEquiv ℝ ℤ r' r hr).toLinearIsometry.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
        refine mul_le_mul ?_ (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
          zero_le_one
        exact (ContinuousLinearMap.norm_precomp_le
          (toLp (p := p) (q := q) (r := r))).trans norm_toLp_le
    _ = 1 := mul_one 1

/-- Injectivity of `dualFromLpConj hr` whenever $1 \le p < q \le \infty$ and
$1 \le r < \infty$. -/
theorem dualFromLpConj_injective (hpq : p < q) (hr : r ≠ ∞) :
    Function.Injective (dualFromLpConj (p := p) (q := q) (r' := r') hr) := by
  intro y₁ y₂ hy
  ext k
  have h := congr_arg (fun f : StrongDual ℝ (BourgainMorreySeq p q r) ↦ f (unitVec hpq k)) hy
  change dualFromLpConj (p := p) (q := q) hr y₁ (unitVec hpq k) =
      dualFromLpConj (p := p) (q := q) hr y₂ (unitVec hpq k) at h
  rw [dualFromLpConj_apply, dualFromLpConj_apply] at h
  have hsum : ∀ y : lp (fun _ : ℤ ↦ ℝ) r',
      (∑' l : ℤ, y l * unitVec (p := p) (q := q) (r := r) hpq k l) = y k := by
    intro y
    have hterm : (fun l : ℤ ↦ y l * unitVec (p := p) (q := q) (r := r) hpq k l) =
        fun l : ℤ ↦ if l = k then y k else 0 := by
      ext l
      rw [unitVec_apply]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk]
    rw [hterm, tsum_ite_eq]
  rwa [hsum y₁, hsum y₂] at h

/-- Continuous linear map $(\ell^p_{q, r}(\mathbb{Z}))^* \hookrightarrow \ell^\infty(\mathbb{Z})$
obtained by restricting bounded linear functionals along $\ell^1(\mathbb{Z}) \hookrightarrow
\ell^p_{q, r}(\mathbb{Z})$. -/
def dualToLpInfty (hpq : p < q) :
    StrongDual ℝ (BourgainMorreySeq p q r) →L[ℝ] lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ((lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm.toLinearIsometry.toContinuousLinearMap).comp
    (ContinuousLinearMap.precomp ℝ (ofLpOne (p := p) (q := q) (r := r) hpq))

/-- Coordinate evaluation of `dualToLpInfty hpq f` at `k` is `f (unitVec hpq k)`. -/
@[simp, grind =]
theorem dualToLpInfty_apply (hpq : p < q) (f : StrongDual ℝ (BourgainMorreySeq p q r)) (k : ℤ) :
    dualToLpInfty (r := r) hpq f k = f (unitVec hpq k) := by
  change (lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm
      (f.comp (ofLpOne (p := p) (q := q) (r := r) hpq)) k = f (unitVec hpq k)
  rw [lp.dualEquiv_symm_apply]
  exact congr_arg f (by ext l; simp [unitVec_apply, Pi.single_apply])

/-- Operator norm bound `‖dualToLpInfty hpq‖ ≤ ‖unitVec hpq 0‖`. -/
theorem norm_dualToLpInfty_le (hpq : p < q) :
    ‖dualToLpInfty (p := p) (q := q) (r := r) hpq‖ ≤
      ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := by
  calc ‖dualToLpInfty (p := p) (q := q) (r := r) hpq‖
      ≤ ‖(lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm.toLinearIsometry.toContinuousLinearMap‖ *
          ‖(ContinuousLinearMap.precomp ℝ (ofLpOne (p := p) (q := q) (r := r) hpq) :
            StrongDual ℝ (BourgainMorreySeq p q r) →L[ℝ]
              StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) 1))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := by
        refine mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) ?_ (norm_nonneg _)
          zero_le_one
        exact (ContinuousLinearMap.norm_precomp_le _).trans_eq (norm_ofLpOne_eq hpq)
    _ = ‖unitVec (p := p) (q := q) (r := r) hpq 0‖ := one_mul _

/-- Injectivity of `dualToLpInfty hpq` whenever $1 \le p < q \le \infty$ and
$1 \le r < \infty$. -/
theorem dualToLpInfty_injective (hpq : p < q) (hr : r ≠ ∞) :
    Function.Injective (dualToLpInfty (p := p) (q := q) (r := r) hpq) := by
  intro f g hfg
  have hcomp :
      f.comp (ofLpOne (p := p) (q := q) (r := r) hpq) =
        g.comp (ofLpOne (p := p) (q := q) (r := r) hpq) := by
    apply (lp.dualEquiv ℝ ℤ ∞ 1 ENNReal.one_ne_top).symm.injective
    exact hfg
  exact DFunLike.coe_injective ((denseRange_ofLpOne hpq hr).equalizer f.continuous g.continuous
    (funext fun y ↦ DFunLike.congr_fun hcomp y))

end DualInclusions

end BourgainMorreySeq

end Papers.arxiv_2602_00322
