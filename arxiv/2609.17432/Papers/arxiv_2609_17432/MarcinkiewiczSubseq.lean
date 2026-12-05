module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.DemiDunfordPettis.Basic
public import Papers.arxiv_2609_17432.Defs
public import Papers.arxiv_2609_17432.WeakL2Space
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Non-Extraction of Strongly Normal Subsequences in the Weak-$\ell_2$ Space

Formalization of Proposition 4.1 in Section 4 of Kąkol, *Normal sequences without strongly
normal subsequences*
(`arXiv:2609.17432`):

1. **Weak nullity and normality of $(\delta_n)$ in $X^*$**: combining $\|\delta_n\|_{X^*} = 1$
   with the $\sqrt{m}$ bound for finite unit-scalar combinations shows $(\delta_n)$ is weakly null
   in $X^*$, hence a normal sequence in $X^*$.
2. **Failure of strongly normal subsequences**: for every infinite $B = \{b_0 < b_1 < \cdots\}$,
   the Marcinkiewicz profile $x_B(b_j) = \sqrt{j+1} - \sqrt{j}$ has $\|x_B\|_X = 1$ and
   $\mathrm{dist}(x_B, D_B(\delta)) = 1$, so $(\delta_n)$ has no strongly normal subsequence.
3. **Non-isomorphism to any $\ell_1(\Gamma)$**: the natural inclusion $\ell_2(\mathbb{N}) \to X$
   is bounded by Cauchy–Schwarz, so $X$ admits a normalized weakly null sequence and fails the
   Schur property; hence $X$ is not isomorphic to $\ell_1(\Gamma)$ for any index set $\Gamma$.

## Main declarations

- `Papers.arxiv_2609_17432.WeakL2Space.tendsto_toWeakSpace_coordFunctional`: weak nullity of
  $(\delta_n)$ in $X^*$.
- `Papers.arxiv_2609_17432.WeakL2Space.isNormalSequence_coordFunctional`: normality of
  $(\delta_n)$.
- `Papers.arxiv_2609_17432.WeakL2Space.marcinkiewiczCoeff`: the Marcinkiewicz weight
  $\sqrt{j+1} - \sqrt{j}$.
- `Papers.arxiv_2609_17432.WeakL2Space.marcinkiewiczVec`: the unit vector $x_B \in X$ associated
  to an infinite subset $B \subseteq \mathbb{N}$.
- `Papers.arxiv_2609_17432.WeakL2Space.marcinkiewiczDualFunctional`: the averaging dual
  functional $v_m^* = (m+1)^{-1/2} \sum_{j=0}^m \delta_{b_j} \in X^*$.
- `Papers.arxiv_2609_17432.WeakL2Space.infDist_marcinkiewiczVec_subseqSummabilityDomain`:
  $\mathrm{dist}(x_B, D_B(\delta)) = 1$.
- `Papers.arxiv_2609_17432.WeakL2Space.not_dense_subseqSummabilityDomain_coordFunctional`:
  $D_B(\delta)$ is not norm dense in $X$.
- `Papers.arxiv_2609_17432.WeakL2Space.not_isStronglyNormalSequence_coordFunctional_subseq`:
  $(\delta_n)$ has no strongly normal subsequence.
- `Papers.arxiv_2609_17432.WeakL2Space.lpTwoToWeakL2`: the bounded inclusion
  $\ell_2(\mathbb{N}) \to X$.
- `Papers.arxiv_2609_17432.WeakL2Space.not_hasSchurProperty`: $X$ fails the Schur property.
- `Papers.arxiv_2609_17432.WeakL2Space.prop_marcinkiewicz_not_isomorphic_lp_one`: $X$ is not
  isomorphic to $\ell_1(\Gamma)$ for any $\Gamma$.
- `Papers.arxiv_2609_17432.WeakL2Space.prop_marcinkiewicz`: combined statement of Proposition 4.1.

## Source correspondence

- `Kakol_normal_sequences_revised.tex` (Section 4, lines 404–442,
  Proposition 4.1; `arXiv:2609.17432`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Filter Topology
open scoped ENNReal

namespace WeakL2Space

private noncomputable def finsetAvg {𝕜 : Type*} [RCLike 𝕜] (x : ℕ → 𝕜)
    (F : {F : Finset ℕ // F.Nonempty}) : ℝ :=
  (∑ n ∈ F.1, ‖x n‖) / Real.sqrt F.1.card

section WeakNullity

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) : ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ j : ℕ, P (n j) := by
  choose f hf_ge hfP using h
  let n : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hstep : ∀ j : ℕ, n j < n (j + 1) := fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (n j)) (hf_ge (n j + 1))
  refine ⟨n, strictMono_nat_of_lt_succ hstep, fun j ↦ ?_⟩
  cases j with
  | zero => exact hfP 0
  | succ k => exact hfP (n k + 1)

/-- **Weak nullity of $(\delta_n)$ in $X^*$**: if some $F \in X^{**}$ satisfied
$|F(\delta_{n_j})| \ge \epsilon > 0$ on a strictly increasing subsequence $(n_j)$, rotating
$F(\delta_{n_j})$ by unit scalars gives $m\epsilon \le \|F\|\sqrt{m}$ for every $m$, a
contradiction. -/
theorem tendsto_toWeakSpace_coordFunctional :
    Tendsto
      (fun n : ℕ ↦ toWeakSpace 𝕜 (StrongDual 𝕜 (WeakL2Space 𝕜)) (coordFunctional 𝕜 n))
      atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 (WeakL2Space 𝕜))),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro F
  rw [map_zero]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hεpos, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖F (coordFunctional 𝕜 n)‖ := by
    intro N
    obtain ⟨n, hnN, hndist⟩ := hfreq N
    rw [dist_zero_right] at hndist
    exact ⟨n, hnN, hndist⟩
  obtain ⟨n, hn_mono, hn_ge⟩ := exists_strictMono_of_forall_exists_ge hfreq'
  have hcontra : ∀ m : ℕ, (m : ℝ) * ε ≤ ‖F‖ * Real.sqrt m := by
    intro m
    let z : Fin m → 𝕜 := fun j ↦ F (coordFunctional 𝕜 (n j.1))
    let c : Fin m → 𝕜 := fun j ↦ star (z j) / (‖z j‖ : 𝕜)
    have hc_norm : ∀ j : Fin m, ‖c j‖ ≤ 1 := by
      intro j
      have hzj_pos : 0 < ‖z j‖ := lt_of_lt_of_le hεpos (hn_ge j.1)
      have hzj_ne : ‖z j‖ ≠ 0 := ne_of_gt hzj_pos
      simp only [c, norm_div, norm_star, RCLike.norm_ofReal, abs_of_pos hzj_pos]
      rw [div_self hzj_ne]
    have hre : ∀ j : Fin m, RCLike.re (c j * z j) = ‖z j‖ := by
      intro j
      have hzj_pos : 0 < ‖z j‖ := lt_of_lt_of_le hεpos (hn_ge j.1)
      have hzj_ne : ‖z j‖ ≠ 0 := ne_of_gt hzj_pos
      have hmul : c j * z j = (‖z j‖⁻¹ : ℝ) • (star (z j) * z j) := by
        simp only [c, div_eq_inv_mul, RCLike.ofReal_inv, Algebra.smul_def]
        ring
      have hstar_re : RCLike.re (star (z j) * z j) = ‖z j‖ ^ 2 := by
        rw [RCLike.star_def, mul_comm, ← RCLike.normSq_eq_def']
        simp [RCLike.normSq_apply]
      rw [hmul, RCLike.smul_re, hstar_re]
      field_simp [hzj_ne]
    have hinj : Function.Injective (fun j : Fin m ↦ n j.1) :=
      fun a b hab ↦ Fin.ext (hn_mono.injective hab)
    have hcomb : ‖∑ j : Fin m, c j • coordFunctional 𝕜 (n j.1)‖ ≤ Real.sqrt m :=
      norm_sum_smul_coordFunctional_le m (fun j : Fin m ↦ n j.1) hinj c hc_norm
    calc
      (m : ℝ) * ε = ∑ _ : Fin m, ε := by simp
      _ ≤ ∑ j : Fin m, ‖z j‖ := Finset.sum_le_sum fun j _ ↦ hn_ge j.1
      _ = ∑ j : Fin m, RCLike.re (c j * z j) := Finset.sum_congr rfl fun j _ ↦ (hre j).symm
      _ = RCLike.re (∑ j : Fin m, c j * z j) := (map_sum RCLike.re _ _).symm
      _ = RCLike.re (F (∑ j : Fin m, c j • coordFunctional 𝕜 (n j.1))) := by
          simp [z, map_sum, map_smul, smul_eq_mul]
      _ ≤ ‖F (∑ j : Fin m, c j • coordFunctional 𝕜 (n j.1))‖ := RCLike.re_le_norm _
      _ ≤ ‖F‖ * ‖∑ j : Fin m, c j • coordFunctional 𝕜 (n j.1)‖ :=
          ContinuousLinearMap.le_opNorm F _
      _ ≤ ‖F‖ * Real.sqrt m := mul_le_mul_of_nonneg_left hcomb (norm_nonneg F)
  let m : ℕ := Nat.ceil ((‖F‖ / ε) ^ 2) + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsq_lt : (‖F‖ / ε) ^ 2 < (m : ℝ) := by
    have hceil : (‖F‖ / ε) ^ 2 ≤ Nat.ceil ((‖F‖ / ε) ^ 2) := Nat.le_ceil _
    have hlt : (Nat.ceil ((‖F‖ / ε) ^ 2) : ℝ) < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    exact lt_of_le_of_lt hceil hlt
  have hdiv_lt : ‖F‖ / ε < Real.sqrt m :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  have hF_lt : ‖F‖ < ε * Real.sqrt m := by
    rw [mul_comm]
    exact (div_lt_iff₀ hεpos).mp hdiv_lt
  have hstrict : ‖F‖ * Real.sqrt m < (m : ℝ) * ε := by
    calc
      ‖F‖ * Real.sqrt m < (ε * Real.sqrt m) * Real.sqrt m :=
        mul_lt_mul_of_pos_right hF_lt hsqrt_pos
      _ = ε * (Real.sqrt m * Real.sqrt m) := mul_assoc _ _ _
      _ = ε * (m : ℝ) := by rw [Real.mul_self_sqrt hm_pos.le]
      _ = (m : ℝ) * ε := mul_comm _ _
  linarith [hcontra m]

/-- The coordinate functionals `(coordFunctional 𝕜 n)` form a **normal sequence** in
`StrongDual 𝕜 (WeakL2Space 𝕜)`. -/
theorem isNormalSequence_coordFunctional :
    IsNormalSequence (coordFunctional 𝕜) := by
  rw [isNormalSequence_iff]
  refine ⟨norm_coordFunctional, fun x ↦ ?_⟩
  have hw := tendsto_toWeakSpace_coordFunctional (𝕜 := 𝕜)
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 (WeakL2Space 𝕜))),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
  let ev : StrongDual 𝕜 (StrongDual 𝕜 (WeakL2Space 𝕜)) :=
    LinearMap.mkContinuous
      ({ toFun := fun f : StrongDual 𝕜 (WeakL2Space 𝕜) ↦ f x
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : StrongDual 𝕜 (WeakL2Space 𝕜) →ₗ[𝕜] 𝕜)
      ‖x‖
      (fun f ↦ by simpa [mul_comm] using f.le_opNorm x)
  simpa [ev] using hw ev

end WeakNullity

section NoStronglyNormalSubsequence

/-- The Marcinkiewicz weight $a_j = \sqrt{j + 1} - \sqrt{j}$ for $j \in \mathbb{N}$
(0-indexed version of $a_j = \sqrt{j} - \sqrt{j - 1}$ for $j \ge 1$). -/
@[expose]
noncomputable def marcinkiewiczCoeff (j : ℕ) : ℝ :=
  Real.sqrt (j + 1) - Real.sqrt j

theorem marcinkiewiczCoeff_def (j : ℕ) :
    marcinkiewiczCoeff j = Real.sqrt (j + 1) - Real.sqrt j :=
  rfl

theorem marcinkiewiczCoeff_nonneg (j : ℕ) : 0 ≤ marcinkiewiczCoeff j := by
  unfold marcinkiewiczCoeff
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))

private lemma marcinkiewiczCoeff_eq_inv (j : ℕ) :
    marcinkiewiczCoeff j = (Real.sqrt (j + 1) + Real.sqrt j)⁻¹ := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hpos : 0 < Real.sqrt (j + 1) + Real.sqrt j := by
    have : 0 < Real.sqrt (j + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.sqrt_nonneg j]
  have hdiff :
      (Real.sqrt (j + 1) - Real.sqrt j) * (Real.sqrt (j + 1) + Real.sqrt j) = 1 := by
    calc
      (Real.sqrt (j + 1) - Real.sqrt j) * (Real.sqrt (j + 1) + Real.sqrt j)
          = Real.sqrt (j + 1) ^ 2 - Real.sqrt j ^ 2 := by ring
      _ = ((j : ℝ) + 1) - (j : ℝ) := by rw [Real.sq_sqrt hj1, Real.sq_sqrt hj0]
      _ = 1 := by ring
  unfold marcinkiewiczCoeff
  exact eq_inv_of_mul_eq_one_left hdiff

theorem antitone_marcinkiewiczCoeff : Antitone marcinkiewiczCoeff := by
  intro i j hij
  rw [marcinkiewiczCoeff_eq_inv i, marcinkiewiczCoeff_eq_inv j]
  have hpos : 0 < Real.sqrt (i + 1) + Real.sqrt i := by
    have : 0 < Real.sqrt (i + 1) := Real.sqrt_pos.mpr (by positivity)
    linarith [Real.sqrt_nonneg i]
  refine inv_anti₀ hpos ?_
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hij')

/-- Telescoping identity $\sum_{j=0}^{m-1} (\sqrt{j+1} - \sqrt{j}) = \sqrt{m}$. -/
theorem sum_marcinkiewiczCoeff (m : ℕ) :
    ∑ j ∈ Finset.range m, marcinkiewiczCoeff j = Real.sqrt m := by
  have h := Finset.sum_range_sub (fun j : ℕ ↦ Real.sqrt j) m
  simpa [marcinkiewiczCoeff] using h

private lemma sum_marcinkiewiczCoeff_le (S : Finset ℕ) :
    ∑ j ∈ S, marcinkiewiczCoeff j ≤ Real.sqrt S.card := by
  let g : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hg_le : ∀ i : Fin S.card, i.1 ≤ g i := by
    rintro ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : g ⟨m, Nat.lt_of_succ_lt hm⟩ < g ⟨m + 1, hm⟩ :=
        g.strictMono (Nat.lt_succ_self m)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) hlt)
  calc
    ∑ j ∈ S, marcinkiewiczCoeff j
        = ∑ j ∈ Finset.univ.map g.toEmbedding, marcinkiewiczCoeff j := by
          congr 1
          ext x
          simp [g]
    _ = ∑ i : Fin S.card, marcinkiewiczCoeff (g i) := Finset.sum_map _ _ _
    _ ≤ ∑ i : Fin S.card, marcinkiewiczCoeff i.1 :=
          Finset.sum_le_sum fun i _ ↦ antitone_marcinkiewiczCoeff (hg_le i)
    _ = ∑ j ∈ Finset.range S.card, marcinkiewiczCoeff j := Fin.sum_univ_eq_sum_range _ _
    _ = Real.sqrt S.card := sum_marcinkiewiczCoeff S.card

private lemma finsetAvg_marcinkiewicz_le_one {𝕜 : Type*} [RCLike 𝕜]
    (B : {B : Set ℕ // B.Infinite}) (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg
      (Function.extend (Nat.nth (· ∈ B.1)) (fun j ↦ (marcinkiewiczCoeff j : 𝕜)) (fun _ ↦ 0))
      F ≤ 1 := by
  classical
  let b : ℕ → ℕ := Nat.nth (· ∈ B.1)
  have hb_inj : Function.Injective b := (Nat.nth_strictMono B.2).injective
  let x₀ : ℕ → 𝕜 := Function.extend b (fun j ↦ (marcinkiewiczCoeff j : 𝕜)) (fun _ ↦ 0)
  let F' : Finset ℕ := F.1.filter (· ∈ Set.range b)
  let S : Finset ℕ := F'.preimage b hb_inj.injOn
  have hS_img : S.image b = F' := by
    ext n
    simp only [S, F', Finset.mem_image, Finset.mem_preimage, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · rintro ⟨hnF, j, rfl⟩
      exact ⟨j, ⟨hnF, ⟨j, rfl⟩⟩, rfl⟩
  have hS_card : S.card ≤ F.1.card := by
    calc
      S.card = (S.image b).card := (Finset.card_image_of_injective _ hb_inj).symm
      _ = F'.card := by rw [hS_img]
      _ ≤ F.1.card := Finset.card_filter_le _ _
  have hsum_F : ∑ n ∈ F.1, ‖x₀ n‖ = ∑ j ∈ S, marcinkiewiczCoeff j := by
    calc
      ∑ n ∈ F.1, ‖x₀ n‖
          = ∑ n ∈ F', ‖x₀ n‖ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun n hnF hnF' ↦ ?_
            have hnot : n ∉ Set.range b := fun hmem ↦
              hnF' (Finset.mem_filter.mpr ⟨hnF, hmem⟩)
            simp [x₀, Function.extend_apply' _ _ _ hnot]
      _ = ∑ n ∈ S.image b, ‖x₀ n‖ := by rw [hS_img]
      _ = ∑ j ∈ S, ‖x₀ (b j)‖ := Finset.sum_image (fun a _ c _ hac ↦ hb_inj hac)
      _ = ∑ j ∈ S, marcinkiewiczCoeff j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [x₀, hb_inj.extend_apply, RCLike.norm_ofReal,
            abs_of_nonneg (marcinkiewiczCoeff_nonneg j)]
  have hsqrt_pos : 0 < Real.sqrt F.1.card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos F.2))
  unfold finsetAvg
  rw [div_le_one hsqrt_pos, hsum_F]
  exact (sum_marcinkiewiczCoeff_le S).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hS_card))

/-- For an infinite subset $B = \{b_0 < b_1 < \cdots\} \subseteq \mathbb{N}$, the Marcinkiewicz
vector $x_B \in X$ given by $x_B(b_j) = \sqrt{j+1} - \sqrt{j}$ and $x_B(n) = 0$ for
$n \notin B$. -/
@[expose]
noncomputable def marcinkiewiczVec (𝕜 : Type*) [RCLike 𝕜]
    (B : {B : Set ℕ // B.Infinite}) : WeakL2Space 𝕜 where
  val := Function.extend (Nat.nth (· ∈ B.1)) (fun j ↦ (marcinkiewiczCoeff j : 𝕜)) (fun _ ↦ 0)
  bddAbove := ⟨1, by rintro _ ⟨F, rfl⟩; exact finsetAvg_marcinkiewicz_le_one B F⟩

/-- The averaging dual functional $v_m^* = (m+1)^{-1/2} \sum_{j=0}^m \delta_{b_j} \in X^*$
(0-indexed version of $v_m^* = m^{-1/2} \sum_{j=1}^m \delta_{b_j}$). -/
@[expose]
noncomputable def marcinkiewiczDualFunctional (𝕜 : Type*) [RCLike 𝕜]
    (B : {B : Set ℕ // B.Infinite}) (m : ℕ) : StrongDual 𝕜 (WeakL2Space 𝕜) :=
  ((Real.sqrt (m + 1))⁻¹ : 𝕜) •
    ∑ j ∈ Finset.range (m + 1), coordFunctional 𝕜 (Nat.nth (· ∈ B.1) j)

section SubseqFailure

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp]
theorem marcinkiewiczVec_apply_nth (B : {B : Set ℕ // B.Infinite}) (j : ℕ) :
    (marcinkiewiczVec 𝕜 B).val (Nat.nth (· ∈ B.1) j) = (marcinkiewiczCoeff j : 𝕜) := by
  have hb_inj : Function.Injective (Nat.nth (· ∈ B.1)) := (Nat.nth_strictMono B.2).injective
  simp [marcinkiewiczVec, hb_inj.extend_apply]

/-- The Marcinkiewicz vector $x_B$ has unit norm $\|x_B\|_X = 1$. -/
@[simp]
theorem norm_marcinkiewiczVec (B : {B : Set ℕ // B.Infinite}) :
    ‖marcinkiewiczVec 𝕜 B‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact norm_le_of_forall_finset_sum_le (marcinkiewiczVec 𝕜 B) fun F hF ↦
      finsetAvg_marcinkiewicz_le_one B ⟨F, hF⟩
  · have h := finset_sum_le_norm (marcinkiewiczVec 𝕜 B)
      ⟨{Nat.nth (· ∈ B.1) 0}, Finset.singleton_nonempty _⟩
    simpa [marcinkiewiczCoeff] using h

/-- Each functional $v_m^*$ has operator norm at most $1$. -/
theorem norm_marcinkiewiczDualFunctional_le (B : {B : Set ℕ // B.Infinite}) (m : ℕ) :
    ‖marcinkiewiczDualFunctional 𝕜 B m‖ ≤ 1 := by
  have hb_inj : Function.Injective (Nat.nth (· ∈ B.1)) := (Nat.nth_strictMono B.2).injective
  have hsum :
      ‖∑ j ∈ Finset.range (m + 1), coordFunctional 𝕜 (Nat.nth (· ∈ B.1) j)‖ ≤
        Real.sqrt (m + 1) := by
    have hfin := norm_sum_smul_coordFunctional_le (m + 1)
      (fun j : Fin (m + 1) ↦ Nat.nth (· ∈ B.1) j.1)
      (fun a b hab ↦ Fin.ext (hb_inj hab))
      (fun _ ↦ (1 : 𝕜))
      (fun _ ↦ by simp)
    rw [← Fin.sum_univ_eq_sum_range]
    simpa using hfin
  have hsqrt_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
  unfold marcinkiewiczDualFunctional
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hsqrt_pos]
  calc
    (Real.sqrt (m + 1))⁻¹ *
        ‖∑ j ∈ Finset.range (m + 1), coordFunctional 𝕜 (Nat.nth (· ∈ B.1) j)‖
        ≤ (Real.sqrt (m + 1))⁻¹ * Real.sqrt (m + 1) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsqrt_pos.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hsqrt_pos)

/-- Each functional $v_m^*$ evaluates to $1$ on $x_B$. -/
@[simp]
theorem marcinkiewiczDualFunctional_apply_marcinkiewiczVec
    (B : {B : Set ℕ // B.Infinite}) (m : ℕ) :
    marcinkiewiczDualFunctional 𝕜 B m (marcinkiewiczVec 𝕜 B) = 1 := by
  have hsqrt_ne : (Real.sqrt (m + 1) : 𝕜) ≠ 0 := by
    have hpos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
    exact RCLike.ofReal_ne_zero.mpr (ne_of_gt hpos)
  unfold marcinkiewiczDualFunctional
  simp only [smul_apply, sum_apply, coordFunctional_apply, marcinkiewiczVec_apply_nth,
    smul_eq_mul]
  rw [← RCLike.ofReal_sum, sum_marcinkiewiczCoeff]
  push_cast
  exact inv_mul_cancel₀ hsqrt_ne

/-- For every $x \in D_B(\delta)$, $\|v_m^*(x)\| \to 0$ as $m \to \infty$. -/
theorem tendsto_norm_marcinkiewiczDualFunctional_of_mem_subseqSummabilityDomain
    (B : {B : Set ℕ // B.Infinite}) {x : WeakL2Space 𝕜}
    (hx : x ∈ subseqSummabilityDomain (coordFunctional 𝕜) B) :
    Tendsto (fun m : ℕ ↦ ‖marcinkiewiczDualFunctional 𝕜 B m x‖) atTop (𝓝 0) := by
  rw [mem_subseqSummabilityDomain_iff] at hx
  have hbound : ∀ m : ℕ,
      ‖marcinkiewiczDualFunctional 𝕜 B m x‖ ≤
        (Real.sqrt (m + 1))⁻¹ * ∑' j : ℕ, ‖x.val (Nat.nth (· ∈ B.1) j)‖ := by
    intro m
    have hsqrt_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
    unfold marcinkiewiczDualFunctional
    simp only [smul_apply, sum_apply, coordFunctional_apply, smul_eq_mul, norm_mul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hsqrt_pos]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
    exact (norm_sum_le _ _).trans
      (hx.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦ norm_nonneg _)
  have hsqrt_tendsto : Tendsto (fun m : ℕ ↦ Real.sqrt (m + 1)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim :
      Tendsto (fun m : ℕ ↦ (Real.sqrt (m + 1))⁻¹ * ∑' j : ℕ, ‖x.val (Nat.nth (· ∈ B.1) j)‖)
        atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_tendsto).mul_const
      (∑' j : ℕ, ‖x.val (Nat.nth (· ∈ B.1) j)‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

/-- **Distance lower bound**: for every infinite $B \subseteq \mathbb{N}$,
$\mathrm{dist}(x_B, D_B(\delta)) = 1$. -/
theorem infDist_marcinkiewiczVec_subseqSummabilityDomain
    (B : {B : Set ℕ // B.Infinite}) :
    Metric.infDist (marcinkiewiczVec 𝕜 B)
      ((subseqSummabilityDomain (coordFunctional 𝕜) B : Submodule 𝕜 (WeakL2Space 𝕜)) :
        Set (WeakL2Space 𝕜)) = 1 := by
  refine infDist_eq_one_of_norm_functional_tendsto
    (norm_marcinkiewiczVec B)
    (subseqSummabilityDomain (coordFunctional 𝕜) B)
    (marcinkiewiczDualFunctional 𝕜 B)
    (norm_marcinkiewiczDualFunctional_le B)
    ?_
    (fun _ hx ↦ tendsto_norm_marcinkiewiczDualFunctional_of_mem_subseqSummabilityDomain B hx)
  simp [marcinkiewiczDualFunctional_apply_marcinkiewiczVec]

/-- For every infinite $B \subseteq \mathbb{N}$, $D_B(\delta)$ is not norm dense in $X$. -/
theorem not_dense_subseqSummabilityDomain_coordFunctional
    (B : {B : Set ℕ // B.Infinite}) :
    ¬ Dense
      ((subseqSummabilityDomain (coordFunctional 𝕜) B : Submodule 𝕜 (WeakL2Space 𝕜)) :
        Set (WeakL2Space 𝕜)) := by
  intro hdense
  obtain ⟨d, hd_dist, hd_mem⟩ :=
    Metric.dense_iff.mp hdense (marcinkiewiczVec 𝕜 B) (1 / 2) (by norm_num)
  rw [Metric.mem_ball, dist_comm] at hd_dist
  have hle :
      Metric.infDist (marcinkiewiczVec 𝕜 B)
        ((subseqSummabilityDomain (coordFunctional 𝕜) B : Submodule 𝕜 (WeakL2Space 𝕜)) :
          Set (WeakL2Space 𝕜)) ≤
        dist (marcinkiewiczVec 𝕜 B) d :=
    Metric.infDist_le_dist_of_mem hd_mem
  rw [infDist_marcinkiewiczVec_subseqSummabilityDomain B] at hle
  linarith

/-- **No strongly normal subsequence**: no strictly increasing subsequence of
`(coordFunctional 𝕜)` is strongly normal. -/
theorem not_isStronglyNormalSequence_coordFunctional_subseq
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ IsStronglyNormalSequence (coordFunctional 𝕜 ∘ φ) :=
  not_isStronglyNormalSequence_subseq_of_forall_not_dense
    (not_dense_subseqSummabilityDomain_coordFunctional (𝕜 := 𝕜)) hφ

end SubseqFailure

end NoStronglyNormalSubsequence

section NonIsomorphicToLpOne

private lemma finsetAvg_lpTwo_le_norm {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2)
    (F : {F : Finset ℕ // F.Nonempty}) :
    finsetAvg (fun n ↦ x n) F ≤ ‖x‖ := by
  have hcs : ∑ n ∈ F.1, ‖x n‖ ≤ Real.sqrt (∑ n ∈ F.1, ‖x n‖ ^ 2) * Real.sqrt F.1.card := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt F.1 (fun n ↦ ‖x n‖) (fun _ ↦ (1 : ℝ))
  have hsum_le : ∑ n ∈ F.1, ‖x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hmem : Memℓp (fun n ↦ x n) 2 := lp.memℓp x
    have hsumm : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) := hmem.summable (by norm_num)
    have hsumm' : Summable (fun n ↦ ‖x n‖ ^ 2) := by
      simpa [Real.rpow_natCast] using hsumm
    have htsum : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      simpa [Real.rpow_natCast] using h
    rw [htsum]
    exact hsumm'.sum_le_tsum F.1 fun _ _ ↦ sq_nonneg _
  have hsqrt_le : Real.sqrt (∑ n ∈ F.1, ‖x n‖ ^ 2) ≤ ‖x‖ := by
    calc
      Real.sqrt (∑ n ∈ F.1, ‖x n‖ ^ 2) ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have hsqrt_pos : 0 < Real.sqrt F.1.card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos F.2))
  unfold finsetAvg
  rw [div_le_iff₀ hsqrt_pos]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt_le hsqrt_pos.le)

/-- The natural bounded linear inclusion $\ell_2(\mathbb{N}) \to X$ with operator norm at most
$1$ (by the Cauchy–Schwarz inequality). -/
@[expose]
noncomputable def lpTwoToWeakL2 (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] WeakL2Space 𝕜 :=
  LinearMap.mkContinuous
    ({ toFun := fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦
         { val := fun n ↦ x n
           bddAbove := ⟨‖x‖, by rintro _ ⟨F, rfl⟩; exact finsetAvg_lpTwo_le_norm x F⟩ }
       map_add' := fun _ _ ↦ by ext n; simp
       map_smul' := fun _ _ ↦ by ext n; simp } :
      lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] WeakL2Space 𝕜)
    1
    (fun x ↦ by
      rw [one_mul]
      exact norm_le_of_forall_finset_sum_le _ fun F hF ↦ finsetAvg_lpTwo_le_norm x ⟨F, hF⟩)

section SchurAndIsomorphism

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp]
theorem lpTwoToWeakL2_apply_val (x : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    (lpTwoToWeakL2 𝕜 x).val n = x n :=
  rfl

@[simp]
theorem lpTwoToWeakL2_single (n : ℕ) (c : 𝕜) :
    lpTwoToWeakL2 𝕜 (lp.single 2 n c) = single 𝕜 n c := by
  ext k
  simp [lp.single_apply]

/-- `WeakL2Space 𝕜` fails the Schur property: the images of the canonical unit vectors of
$\ell_2(\mathbb{N})$ under `lpTwoToWeakL2 𝕜` form a normalized weakly null sequence in
`WeakL2Space 𝕜`. -/
theorem not_hasSchurProperty :
    ¬ PaperLib.NormedSpace.HasSchurProperty 𝕜 (WeakL2Space 𝕜) := by
  intro hSchur
  let e : ℕ → WeakL2Space 𝕜 := fun n ↦ lpTwoToWeakL2 𝕜 (lp.single 2 n (1 : 𝕜))
  have he_weak : Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 (WeakL2Space 𝕜) (e n)) atTop (𝓝 0) := by
    have hmap :
        Tendsto
          (fun n : ℕ ↦
            WeakSpace.map (lpTwoToWeakL2 𝕜)
              (toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp.single 2 n (1 : 𝕜))))
          atTop (𝓝 (WeakSpace.map (lpTwoToWeakL2 𝕜) 0)) :=
      (WeakSpace.map (lpTwoToWeakL2 𝕜)).continuous.tendsto 0 |>.comp
        (PaperLib.lp.tendsto_toWeakSpace_single_two_zero (𝕜 := 𝕜))
    simp only [e, map_zero] at hmap ⊢
    exact hmap
  have he_norm : Tendsto e atTop (𝓝 0) := hSchur.tendsto_zero he_weak
  have he_lim : Tendsto (fun n : ℕ ↦ ‖e n‖) atTop (𝓝 0) := by
    simpa using he_norm.norm
  have he_one : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by simp [e]
  simp_rw [he_one] at he_lim
  exact one_ne_zero (tendsto_const_nhds_iff.mp he_lim)

/-- **Proposition 4.1 (non-isomorphism part)**: for every index set $\Gamma$, the Marcinkiewicz
space `WeakL2Space 𝕜` is not linearly homeomorphic to $\ell_1(\Gamma)$. -/
theorem prop_marcinkiewicz_not_isomorphic_lp_one (Γ : Type*) :
    IsEmpty (WeakL2Space 𝕜 ≃L[𝕜] lp (fun _ : Γ ↦ 𝕜) 1) := by
  refine ⟨fun e ↦ not_hasSchurProperty (𝕜 := 𝕜) ?_⟩
  rw [PaperLib.NormedSpace.hasSchurProperty_iff_tendsto_zero]
  intro x hx
  let f : WeakL2Space 𝕜 →L[𝕜] lp (fun _ : Γ ↦ 𝕜) 1 := e
  have hx_lp :
      Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) (e (x n))) atTop (𝓝 0) := by
    have hmap :
        Tendsto (fun n : ℕ ↦ WeakSpace.map f (toWeakSpace 𝕜 (WeakL2Space 𝕜) (x n)))
          atTop (𝓝 (WeakSpace.map f 0)) :=
      (WeakSpace.map f).continuous.tendsto 0 |>.comp hx
    simp only [f, map_zero] at hmap
    exact hmap
  have he_zero : Tendsto (fun n : ℕ ↦ e (x n)) atTop (𝓝 0) :=
    (PaperLib.lp.hasSchurProperty_one (𝕜 := 𝕜) (ι := Γ)).tendsto_zero hx_lp
  have hinv : Tendsto (fun n : ℕ ↦ e.symm (e (x n))) atTop (𝓝 (e.symm 0)) :=
    e.symm.continuous.tendsto 0 |>.comp he_zero
  simpa only [ContinuousLinearEquiv.symm_apply_apply, map_zero] using hinv

/-- **Proposition 4.1**: the coordinate functionals
$(\delta_n)$ form a normalized weakly null sequence in $X^*$ with no strongly normal
subsequence, and $X$ is not isomorphic to $\ell_1(\Gamma)$ for any index set $\Gamma$. -/
theorem prop_marcinkiewicz :
    (∀ n : ℕ, ‖coordFunctional 𝕜 n‖ = 1) ∧
    Tendsto
      (fun n : ℕ ↦ toWeakSpace 𝕜 (StrongDual 𝕜 (WeakL2Space 𝕜)) (coordFunctional 𝕜 n))
      atTop (𝓝 0) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ IsStronglyNormalSequence (coordFunctional 𝕜 ∘ φ)) ∧
    (∀ Γ : Type*, IsEmpty (WeakL2Space 𝕜 ≃L[𝕜] lp (fun _ : Γ ↦ 𝕜) 1)) :=
  ⟨norm_coordFunctional,
   tendsto_toWeakSpace_coordFunctional,
   fun _ hφ ↦ not_isStronglyNormalSequence_coordFunctional_subseq hφ,
   prop_marcinkiewicz_not_isomorphic_lp_one⟩

end SchurAndIsomorphism

end NonIsomorphicToLpOne

end WeakL2Space

end Papers.arxiv_2609_17432

end
