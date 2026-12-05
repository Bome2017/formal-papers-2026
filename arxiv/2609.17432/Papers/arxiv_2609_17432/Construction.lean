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

public import PaperLib.Analysis.NormedSpace.BanachCardinality
public import Papers.arxiv_2609_17432.Defs
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries

/-!
# Construction of a Normal Sequence with Distant Subsequence Summability Domains

Formalization of Section 2 Proposition 2.1 of Jerzy Kąkol,
*"Normal sequences without strongly normal subsequences"*, constructing a normalized weakly null
sequence $(y_n^*) \subset \ell_1([\mathbb{N}]^\infty)^*$ whose subsequence summability domains
$D_B(y^*)$ are all at distance $1$ from the corresponding basis vectors $e_B$.

## Main declarations

- `Papers.arxiv_2609_17432.InfNatSubsets`: the index set $[\mathbb{N}]^\infty$ of infinite
  subsets of $\mathbb{N}$.
- `Papers.arxiv_2609_17432.mk_infNatSubsets`: cardinality identity
  $|[\mathbb{N}]^\infty| = \mathfrak{c}$.
- `Papers.arxiv_2609_17432.coeffReal`: the coefficient function $y_n^*(A)$ equal to $1/(j+1)$
  when $n$ is the $j$-th element of $A$ ($0$-indexed) and $0$ when $n \notin A$.
- `Papers.arxiv_2609_17432.constructionSeq`: the dual sequence
  $(y_n^*) \subset \ell_1([\mathbb{N}]^\infty)^*$.
- `Papers.arxiv_2609_17432.norm_constructionSeq`: unit norm identity $\|y_n^*\| = 1$.
- `Papers.arxiv_2609_17432.tendsto_toWeakSpace_constructionSeq_zero`: weak nullity of $(y_n^*)$
  in $\ell_1([\mathbb{N}]^\infty)^*$.
- `Papers.arxiv_2609_17432.isNormalSequence_constructionSeq`: $(y_n^*)$ is normal.
- `Papers.arxiv_2609_17432.harmonicPartial` and
  `Papers.arxiv_2609_17432.constructionPartialSum`: partial sums $H_m$ and
  $S_m^* = \sum_{j=0}^{m-1} y_{b_j}^*$ with $\|S_m^*\| = H_m$ (`\eqref{eq:partial-sums}`).
- `Papers.arxiv_2609_17432.infDist_single_subseqSummabilityDomain_constructionSeq`: distance
  identity $\mathrm{dist}(e_B, D_B(y^*)) = 1$ for every $B \in [\mathbb{N}]^\infty$.
- `Papers.arxiv_2609_17432.prop_construction`: combined statement of Proposition 2.1.

## Source correspondence

- `Kakol_normal_sequences_revised.tex`:
  - Section 2, lines 128–190 (, `\eqref{eq:partial-sums}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology
open scoped ENNReal

section IndexFamily

/-- The family $[\mathbb{N}]^\infty$ of all infinite subsets of $\mathbb{N}$. -/
abbrev InfNatSubsets : Type := {A : Set ℕ // A.Infinite}

private lemma countable_setOf_finite_nat : Countable {A : Set ℕ | A.Finite} := by
  have hsurj : Function.Surjective (fun s : Finset ℕ ↦ (⟨(s : Set ℕ), s.finite_toSet⟩ :
      {A : Set ℕ | A.Finite})) := by
    rintro ⟨A, hA⟩
    exact ⟨hA.toFinset, Subtype.ext hA.coe_toFinset⟩
  exact hsurj.countable

/-- The family $[\mathbb{N}]^\infty$ of infinite subsets of $\mathbb{N}$ has cardinality
$\mathfrak{c} = 2^{\aleph_0}$. -/
theorem mk_infNatSubsets : #InfNatSubsets = 𝔠 := by
  refine le_antisymm ?_ ?_
  · calc
      #InfNatSubsets ≤ #(Set ℕ) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = 𝔠 := Cardinal.mk_set_nat
  · by_contra hlt
    push Not at hlt
    let S : Set (Set ℕ) := {A : Set ℕ | A.Infinite}
    have hfin_lt : Cardinal.mk (Sᶜ : Set (Set ℕ)) < 𝔠 := by
      have heq : Sᶜ = {A : Set ℕ | A.Finite} := by
        ext A
        exact Set.not_infinite
      rw [heq]
      have : Countable {A : Set ℕ | A.Finite} := countable_setOf_finite_nat
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_continuum
    have hsum : Cardinal.mk S + Cardinal.mk (Sᶜ : Set (Set ℕ)) = #(Set ℕ) :=
      Cardinal.mk_sum_compl S
    have hlt_sum : Cardinal.mk S + Cardinal.mk (Sᶜ : Set (Set ℕ)) < 𝔠 :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt hfin_lt
    rw [hsum, Cardinal.mk_set_nat] at hlt_sum
    exact lt_irrefl 𝔠 hlt_sum

end IndexFamily

section Construction

/-- Real-valued coefficient $y_n^*(A)$ for $A \in [\mathbb{N}]^\infty$: equal to
$1 / (\mathrm{count}_A(n) + 1)$ when $n \in A$, and $0$ when $n \notin A$. -/
noncomputable def coeffReal (n : ℕ) (A : InfNatSubsets) : ℝ :=
  @ite _ (n ∈ A.1) (Classical.propDecidable _)
    (1 / ((@Nat.count (· ∈ A.1) (Classical.decPred _) n + 1 : ℕ) : ℝ)) 0

private lemma coeffReal_nonneg (n : ℕ) (A : InfNatSubsets) : 0 ≤ coeffReal n A := by
  classical
  rw [coeffReal]
  split_ifs
  · positivity
  · exact le_rfl

private lemma coeffReal_le_one (n : ℕ) (A : InfNatSubsets) : coeffReal n A ≤ 1 := by
  classical
  rw [coeffReal]
  split_ifs
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 1 _
  · exact zero_le_one

/-- Value of `coeffReal n A` when `n ∈ A.1`. -/
theorem coeffReal_of_mem {n : ℕ} {A : InfNatSubsets} (hn : n ∈ A.1) :
    coeffReal n A = 1 / ((@Nat.count (· ∈ A.1) (Classical.decPred _) n + 1 : ℕ) : ℝ) := by
  classical
  rw [coeffReal]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- Value of `coeffReal n A` when `n ∉ A.1`. -/
theorem coeffReal_of_notMem {n : ℕ} {A : InfNatSubsets} (hn : n ∉ A.1) :
    coeffReal n A = 0 := by
  classical
  rw [coeffReal]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- Value of `coeffReal` at the `j`-th element (`0`-indexed) of `A`. -/
theorem coeffReal_nth (A : InfNatSubsets) (j : ℕ) :
    coeffReal (Nat.nth (· ∈ A.1) j) A = 1 / ((j + 1 : ℕ) : ℝ) := by
  classical
  have hmem : Nat.nth (· ∈ A.1) j ∈ A.1 := Nat.nth_mem_of_infinite A.2 j
  rw [coeffReal_of_mem hmem]
  have hcnt : Nat.count (· ∈ A.1) (Nat.nth (· ∈ A.1) j) = j :=
    Nat.nth_injective A.2 (Nat.nth_count hmem)
  rw [hcnt]

private lemma coeffReal_ici_self (n : ℕ) :
    coeffReal n ⟨Set.Ici n, Set.Ici_infinite n⟩ = 1 := by
  have h0 : Nat.nth (· ∈ Set.Ici n) 0 = n := by
    rw [Nat.nth_zero]
    exact csInf_Ici
  have h := coeffReal_nth ⟨Set.Ici n, Set.Ici_infinite n⟩ 0
  rw [h0] at h
  simpa using h

private noncomputable def coeffLpInfty (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    lp (fun _ : InfNatSubsets ↦ 𝕜) ⊤ :=
  ⟨fun A ↦ (coeffReal n A : 𝕜), memℓp_infty ⟨1, by
    rintro _ ⟨A, rfl⟩
    dsimp only
    rw [RCLike.norm_ofReal, abs_of_nonneg (coeffReal_nonneg n A)]
    exact coeffReal_le_one n A⟩⟩

/-- The dual sequence $(y_n^*) \subset \ell_1([\mathbb{N}]^\infty)^*$ defined by
$y_n^*(A) = 1 / (j + 1)$ when $n$ is the $j$-th element of $A$ ($0$-indexed) and $0$ when
$n \notin A$. -/
noncomputable def constructionSeq (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :=
  lp.dualEquiv 𝕜 InfNatSubsets ⊤ 1 (by norm_num) (coeffLpInfty 𝕜 n)

/-- Formula for `constructionSeq 𝕜 n` applied to an arbitrary element of
$\ell_1([\mathbb{N}]^\infty)$. -/
theorem constructionSeq_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ)
    (x : lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :
    constructionSeq 𝕜 n x = ∑' A : InfNatSubsets, (coeffReal n A : 𝕜) * x A :=
  lp.dualEquiv_apply (by norm_num) (coeffLpInfty 𝕜 n) x

/-- Evaluation of `constructionSeq 𝕜 n` on a basis vector $e_A$. -/
@[simp]
theorem constructionSeq_apply_single {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (A : InfNatSubsets) :
    constructionSeq 𝕜 n (lp.single 1 A 1) = (coeffReal n A : 𝕜) := by
  rw [constructionSeq, lp.dualEquiv_apply_single]
  simp [coeffLpInfty]

/-- Every functional `constructionSeq 𝕜 n` lies on the unit sphere
(`‖constructionSeq 𝕜 n‖ = 1`). -/
theorem norm_constructionSeq {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    ‖constructionSeq 𝕜 n‖ = 1 := by
  have : Nonempty InfNatSubsets := ⟨⟨Set.univ, Set.infinite_univ⟩⟩
  rw [ContinuousLinearMap.norm_eq_ciSup_norm_lp_single]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A ↦ ?_
    rw [constructionSeq_apply_single, RCLike.norm_ofReal, abs_of_nonneg (coeffReal_nonneg n A)]
    exact coeffReal_le_one n A
  · refine le_ciSup_of_le ⟨1, by
      rintro _ ⟨A, rfl⟩
      dsimp only
      rw [constructionSeq_apply_single, RCLike.norm_ofReal, abs_of_nonneg (coeffReal_nonneg n A)]
      exact coeffReal_le_one n A⟩ ⟨Set.Ici n, Set.Ici_infinite n⟩ ?_
    rw [constructionSeq_apply_single, coeffReal_ici_self, RCLike.ofReal_one, norm_one]

private lemma summable_one_div_succ_sq :
    Summable (fun j : ℕ ↦ (1 / ((j + 1 : ℕ) : ℝ)) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun j ↦ ?_
  simp [one_div, inv_pow]

private lemma summable_lp_two_comp_nth {𝕜 : Type*} [RCLike 𝕜]
    (z : lp (fun _ : ℕ ↦ 𝕜) 2) (A : InfNatSubsets) :
    Summable (fun j : ℕ ↦ ‖z (Nat.nth (· ∈ A.1) j)‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hz : Summable (fun k : ℕ ↦ ‖z k‖ ^ 2) := by
    have h := (memℓp_gen_iff hp).mp (lp.memℓp z)
    simpa using h
  exact hz.comp_injective (Nat.nth_injective A.2)

private lemma tsum_lp_two_comp_nth_le {𝕜 : Type*} [RCLike 𝕜]
    (z : lp (fun _ : ℕ ↦ 𝕜) 2) (A : InfNatSubsets) :
    ∑' j : ℕ, ‖z (Nat.nth (· ∈ A.1) j)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hz : Summable (fun k : ℕ ↦ ‖z k‖ ^ 2) := by
    have h := (memℓp_gen_iff hp).mp (lp.memℓp z)
    simpa using h
  have hle : ∑' j : ℕ, ‖z (Nat.nth (· ∈ A.1) j)‖ ^ 2 ≤ ∑' k : ℕ, ‖z k‖ ^ 2 :=
    (summable_lp_two_comp_nth z A).tsum_le_tsum_of_inj (Nat.nth (· ∈ A.1))
      (Nat.nth_injective A.2) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hz
  have hnorm : ‖z‖ ^ 2 = ∑' k : ℕ, ‖z k‖ ^ 2 := by
    rw [lp.norm_eq_tsum_rpow hp]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    exact Real.rpow_inv_natCast_pow (tsum_nonneg fun _ ↦ sq_nonneg _) (by norm_num : 2 ≠ 0)
  linarith

private lemma summable_and_norm_tsum_nth_div_succ {𝕜 : Type*} [RCLike 𝕜]
    (z : lp (fun _ : ℕ ↦ 𝕜) 2) (A : InfNatSubsets) :
    Summable (fun j : ℕ ↦ z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)) ∧
      ‖∑' j : ℕ, z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖ ≤
        Real.sqrt (∑' j : ℕ, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2) * ‖z‖ := by
  set C₂ : ℝ := ∑' j : ℕ, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2
  have hC₂_nonneg : 0 ≤ C₂ := tsum_nonneg fun _ ↦ sq_nonneg _
  have hpartial : ∀ s : Finset ℕ,
      ∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖ ≤ Real.sqrt C₂ * ‖z‖ := by
    intro s
    have hterm : ∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖ =
        ∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j)‖ * (1 / ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_div, RCLike.norm_natCast, div_eq_mul_inv, one_div]
    rw [hterm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j ↦ ‖z (Nat.nth (· ∈ A.1) j)‖) (fun j ↦ 1 / ((j + 1 : ℕ) : ℝ))
    have h1 : ∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j)‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      ((summable_lp_two_comp_nth z A).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans
        (tsum_lp_two_comp_nth_le z A)
    have h2 : ∑ j ∈ s, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ C₂ :=
      summable_one_div_succ_sq.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    have hsq : (∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j)‖ * (1 / ((j + 1 : ℕ) : ℝ))) ^ 2 ≤
        (Real.sqrt C₂ * ‖z‖) ^ 2 := by
      calc
        (∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j)‖ * (1 / ((j + 1 : ℕ) : ℝ))) ^ 2
            ≤ (∑ j ∈ s, ‖z (Nat.nth (· ∈ A.1) j)‖ ^ 2) *
                (∑ j ∈ s, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2) := hcs
        _ ≤ ‖z‖ ^ 2 * C₂ :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (Real.sqrt C₂ * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC₂_nonneg, mul_comm]
    have hrhs_nonneg : 0 ≤ Real.sqrt C₂ * ‖z‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [Finset.sum_nonneg (s := s) fun j _ ↦
      mul_nonneg (norm_nonneg (z (Nat.nth (· ∈ A.1) j)))
        (by positivity : 0 ≤ 1 / ((j + 1 : ℕ) : ℝ))]
  have hsum_norm : Summable (fun j : ℕ ↦ ‖z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hpartial
  refine ⟨hsum_norm.of_norm, ?_⟩
  calc
    ‖∑' j : ℕ, z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖
        ≤ ∑' j : ℕ, ‖z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜)‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ Real.sqrt C₂ * ‖z‖ := hsum_norm.tsum_le_of_sum_le hpartial

private noncomputable def l2ToLpInftyOp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : InfNatSubsets ↦ 𝕜) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        ⟨fun A ↦ ∑' j : ℕ, z (Nat.nth (· ∈ A.1) j) / ((j + 1 : ℕ) : 𝕜),
          memℓp_infty ⟨Real.sqrt (∑' j : ℕ, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2) * ‖z‖, by
            rintro _ ⟨A, rfl⟩
            exact (summable_and_norm_tsum_nth_div_succ z A).2⟩⟩
      map_add' := fun z w ↦ by
        apply lp.ext
        funext A
        simp only [lp.coeFn_add, Pi.add_apply]
        have hsum1 := (summable_and_norm_tsum_nth_div_succ z A).1
        have hsum2 := (summable_and_norm_tsum_nth_div_succ w A).1
        rw [← hsum1.tsum_add hsum2]
        refine tsum_congr fun j ↦ ?_
        rw [add_div]
      map_smul' := fun c z ↦ by
        apply lp.ext
        funext A
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum := (summable_and_norm_tsum_nth_div_succ z A).1
        rw [← hsum.tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [mul_div_assoc] }
    (Real.sqrt (∑' j : ℕ, (1 / ((j + 1 : ℕ) : ℝ)) ^ 2))
    fun z ↦ by
      have : Nonempty InfNatSubsets := ⟨⟨Set.univ, Set.infinite_univ⟩⟩
      rw [lp.norm_eq_ciSup]
      refine ciSup_le fun A ↦ ?_
      exact (summable_and_norm_tsum_nth_div_succ z A).2

private noncomputable def l2ToDualOp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :=
  ((lp.dualEquiv 𝕜 InfNatSubsets ⊤ 1 (by norm_num)).toContinuousLinearEquiv :
    lp (fun _ : InfNatSubsets ↦ 𝕜) ⊤ →L[𝕜] StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)).comp
    (l2ToLpInftyOp 𝕜)

private lemma l2ToDualOp_single (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    l2ToDualOp 𝕜 (lp.single 2 n 1) = constructionSeq 𝕜 n := by
  classical
  refine congrArg (lp.dualEquiv 𝕜 InfNatSubsets ⊤ 1 (by norm_num)) ?_
  apply lp.ext
  funext A
  change ∑' j : ℕ, (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) (Nat.nth (· ∈ A.1) j) /
    ((j + 1 : ℕ) : 𝕜) = (coeffReal n A : 𝕜)
  by_cases hn : n ∈ A.1
  · let j₀ := Nat.count (· ∈ A.1) n
    have hj₀ : Nat.nth (· ∈ A.1) j₀ = n := Nat.nth_count hn
    rw [tsum_eq_single j₀]
    · rw [hj₀, lp.single_apply_self, coeffReal_of_mem hn]
      push_cast
      rfl
    · intro j hj
      have hne : Nat.nth (· ∈ A.1) j ≠ n := by
        intro heq
        exact hj (Nat.nth_injective A.2 (heq.trans hj₀.symm))
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜) hne, zero_div]
  · rw [coeffReal_of_notMem hn, RCLike.ofReal_zero]
    have hzero :
        (fun j : ℕ ↦ (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) (Nat.nth (· ∈ A.1) j) /
          ((j + 1 : ℕ) : 𝕜)) = fun _ ↦ 0 := by
      ext j
      have hne : Nat.nth (· ∈ A.1) j ≠ n := fun heq ↦ hn (heq ▸ Nat.nth_mem_of_infinite A.2 j)
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜) hne, zero_div]
    rw [hzero, tsum_zero]

/-- A unit-sphere sequence in `StrongDual 𝕜 E` that converges to `0` in `WeakSpace` is normal. -/
theorem isNormalSequence_of_tendsto_toWeakSpace_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {y : ℕ → StrongDual 𝕜 E}
    (hnorm : ∀ n : ℕ, ‖y n‖ = 1)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (y n)) atTop (𝓝 0)) :
    IsNormalSequence y := by
  rw [isNormalSequence_iff]
  refine ⟨hnorm, fun x ↦ ?_⟩
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mp hweak
    (ContinuousLinearMap.apply 𝕜 𝕜 x)
  simpa using heval

private lemma tendsto_toWeakSpace_single_two_zero (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp.single 2 n 1))
      atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp.single 2 n 1))
    atTop (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) 0))
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  obtain ⟨z, rfl⟩ := (lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num)).surjective f
  have hcoord : (fun n : ℕ ↦ lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num) z (lp.single 2 n 1)) =
      fun n : ℕ ↦ z n := by
    ext n
    rw [lp.dualEquiv_apply_single, mul_one]
  rw [hcoord, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsq : Summable (fun n : ℕ ↦ ‖z n‖ ^ 2) := by
    simpa using (memℓp_gen_iff hp).mp (lp.memℓp z)
  have hsq0 : Tendsto (fun n : ℕ ↦ ‖z n‖ ^ 2) atTop (𝓝 0) := hsq.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq (norm_nonneg (z n))

/-- The sequence `constructionSeq 𝕜` is weakly null in $\ell_1([\mathbb{N}]^\infty)^*$. -/
theorem tendsto_toWeakSpace_constructionSeq_zero (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto
      (fun n : ℕ ↦
        toWeakSpace 𝕜 (StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) (constructionSeq 𝕜 n))
      atTop (𝓝 0) := by
  have h0 : WeakSpace.map (l2ToDualOp 𝕜) 0 = 0 := map_zero _
  have hcont := ((WeakSpace.map (l2ToDualOp 𝕜)).continuous.tendsto 0).comp
    (tendsto_toWeakSpace_single_two_zero 𝕜)
  rw [h0] at hcont
  refine hcont.congr fun n ↦ ?_
  change WeakSpace.map (l2ToDualOp 𝕜) (lp.single 2 n 1) =
    toWeakSpace 𝕜 _ (constructionSeq 𝕜 n)
  rw [WeakSpace.map_apply, l2ToDualOp_single]
  rfl

/-- The sequence `constructionSeq 𝕜` is normal. -/
theorem isNormalSequence_constructionSeq (𝕜 : Type*) [RCLike 𝕜] :
    IsNormalSequence (constructionSeq 𝕜) :=
  isNormalSequence_of_tendsto_toWeakSpace_zero norm_constructionSeq
    (tendsto_toWeakSpace_constructionSeq_zero 𝕜)

/-- The $m$-th harmonic partial sum $H_m = \sum_{j=0}^{m-1} \frac{1}{j+1}$. -/
noncomputable def harmonicPartial (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, 1 / ((j + 1 : ℕ) : ℝ)

private lemma harmonicPartial_nonneg (m : ℕ) : 0 ≤ harmonicPartial m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Positivity of `harmonicPartial (m + 1)`. -/
theorem harmonicPartial_succ_pos (m : ℕ) : 0 < harmonicPartial (m + 1) := by
  have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  have hle : (1 : ℝ) ≤ harmonicPartial (m + 1) := by
    simpa [harmonicPartial] using
      Finset.single_le_sum (f := fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ))
        (fun _ _ ↦ by positivity) hmem
  linarith

/-- Divergence of the harmonic partial sums $H_m \to \infty$. -/
theorem tendsto_harmonicPartial_atTop :
    Tendsto harmonicPartial atTop atTop := by
  have hnot : ¬ Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) := fun h ↦
    Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ))).mp h)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun _ ↦ by positivity)).mp hnot

/-- The $m$-th partial sum $S_m^* = \sum_{j=0}^{m-1} y_{b_j}^*$ along
$B = \{b_0 < b_1 < \cdots\}$. -/
noncomputable def constructionPartialSum (𝕜 : Type*) [RCLike 𝕜] (B : InfNatSubsets) (m : ℕ) :
    StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :=
  ∑ j ∈ Finset.range m, constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j)

/-- Evaluation of `constructionPartialSum 𝕜 B m` on an element `x`. -/
theorem constructionPartialSum_apply {𝕜 : Type*} [RCLike 𝕜] (B : InfNatSubsets) (m : ℕ)
    (x : lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :
    constructionPartialSum 𝕜 B m x =
      ∑ j ∈ Finset.range m, constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) x := by
  rw [constructionPartialSum, sum_apply]

private lemma sum_coeffReal_nth_le_harmonicPartial (A B : InfNatSubsets) (m : ℕ) :
    ∑ j ∈ Finset.range m, coeffReal (Nat.nth (· ∈ B.1) j) A ≤ harmonicPartial m := by
  classical
  let S : Finset ℕ := (Finset.range m).filter (fun j ↦ Nat.nth (· ∈ B.1) j ∈ A.1)
  have hsum_filter :
      ∑ j ∈ Finset.range m, coeffReal (Nat.nth (· ∈ B.1) j) A =
        ∑ j ∈ S, 1 / ((Nat.count (· ∈ A.1) (Nat.nth (· ∈ B.1) j) + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m)
      (fun j ↦ Nat.nth (· ∈ B.1) j ∈ A.1)]
    have hrest :
        ∑ j ∈ (Finset.range m).filter (fun j ↦ ¬ Nat.nth (· ∈ B.1) j ∈ A.1),
          coeffReal (Nat.nth (· ∈ B.1) j) A = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      exact coeffReal_of_notMem hj.2
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    exact coeffReal_of_mem hj.2
  rw [hsum_filter]
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let g : Fin S.card → ℕ := fun k ↦ Nat.count (· ∈ A.1) (Nat.nth (· ∈ B.1) (e k))
  have hg_mono : StrictMono g := by
    intro k₁ k₂ hk
    have he_lt : e k₁ < e k₂ := e.strictMono hk
    have hnth_lt : Nat.nth (· ∈ B.1) (e k₁) < Nat.nth (· ∈ B.1) (e k₂) :=
      Nat.nth_strictMono B.2 he_lt
    have hk₁_mem : Nat.nth (· ∈ B.1) (e k₁) ∈ A.1 :=
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl k₁)).2
    have hsucc : Nat.count (· ∈ A.1) (Nat.nth (· ∈ B.1) (e k₁) + 1) =
        Nat.count (· ∈ A.1) (Nat.nth (· ∈ B.1) (e k₁)) + 1 := by
      rw [Nat.count_succ, ite_eq_left_iff.mpr fun h ↦ absurd hk₁_mem h]
    have hle := Nat.count_monotone (· ∈ A.1) (Nat.succ_le_of_lt hnth_lt)
    rw [Nat.succ_eq_add_one] at hle
    dsimp only [g]
    omega
  have hle_idx : ∀ i : ℕ, (hi : i < S.card) → i ≤ g ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hlt : g ⟨i, Nat.lt_of_succ_lt hi⟩ < g ⟨i + 1, hi⟩ :=
        hg_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi)) hlt)
  have hbij :
      ∑ j ∈ S, 1 / ((Nat.count (· ∈ A.1) (Nat.nth (· ∈ B.1) j) + 1 : ℕ) : ℝ) =
        ∑ k : Fin S.card, 1 / ((g k + 1 : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun (k : Fin S.card) _ ↦ e k)
      (fun k _ ↦ S.orderEmbOfFin_mem rfl k)
      (fun k₁ _ k₂ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨(S.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, ?_⟩)
      (fun _ _ ↦ rfl)
    dsimp only [e, Finset.orderEmbOfFin]
    simp
  rw [hbij]
  calc
    ∑ k : Fin S.card, 1 / ((g k + 1 : ℕ) : ℝ)
        ≤ ∑ k : Fin S.card, 1 / (((k : ℕ) + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right (hle_idx k.1 k.2) 1
    _ = ∑ k ∈ Finset.range S.card, 1 / ((k + 1 : ℕ) : ℝ) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)) S.card
    _ ≤ harmonicPartial m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
        (fun _ _ _ ↦ by positivity)
      calc
        S.card ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m

/-- Evaluation of `constructionPartialSum 𝕜 B m` on $e_B$ equals the $m$-th harmonic sum
$H_m$. -/
theorem constructionPartialSum_apply_single_self {𝕜 : Type*} [RCLike 𝕜]
    (B : InfNatSubsets) (m : ℕ) :
    constructionPartialSum 𝕜 B m (lp.single 1 B 1) = (harmonicPartial m : 𝕜) := by
  rw [constructionPartialSum, sum_apply]
  simp only [constructionSeq_apply_single, coeffReal_nth, harmonicPartial, RCLike.ofReal_sum]

/-- Norm identity `\eqref{eq:partial-sums}`: $\|S_m^*\| = H_m$. -/
theorem norm_constructionPartialSum {𝕜 : Type*} [RCLike 𝕜]
    (B : InfNatSubsets) (m : ℕ) :
    ‖constructionPartialSum 𝕜 B m‖ = harmonicPartial m := by
  have : Nonempty InfNatSubsets := ⟨⟨Set.univ, Set.infinite_univ⟩⟩
  rw [ContinuousLinearMap.norm_eq_ciSup_norm_lp_single]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A ↦ ?_
    rw [constructionPartialSum, sum_apply]
    simp only [constructionSeq_apply_single, ← RCLike.ofReal_sum, RCLike.norm_ofReal]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ coeffReal_nonneg _ _)]
    exact sum_coeffReal_nth_le_harmonicPartial A B m
  · refine le_ciSup_of_le ⟨harmonicPartial m, by
      rintro _ ⟨A, rfl⟩
      dsimp only
      rw [constructionPartialSum, sum_apply]
      simp only [constructionSeq_apply_single, ← RCLike.ofReal_sum, RCLike.norm_ofReal]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ coeffReal_nonneg _ _)]
      exact sum_coeffReal_nth_le_harmonicPartial A B m⟩ B ?_
    rw [constructionPartialSum_apply_single_self, RCLike.norm_ofReal,
      abs_of_nonneg (harmonicPartial_nonneg m)]

/-- Distance identity from Proposition 2.1: for every
$B \in [\mathbb{N}]^\infty$, $\mathrm{dist}(e_B, D_B(y^*)) = 1$. -/
theorem infDist_single_subseqSummabilityDomain_constructionSeq (𝕜 : Type*) [RCLike 𝕜]
    (B : InfNatSubsets) :
    Metric.infDist (lp.single 1 B (1 : 𝕜))
      (subseqSummabilityDomain (constructionSeq 𝕜) B :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) = 1 := by
  let v : ℕ → StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1) := fun m ↦
    (1 / (harmonicPartial (m + 1) : 𝕜)) • constructionPartialSum 𝕜 B (m + 1)
  refine infDist_eq_one_of_norm_functional_tendsto ?_ _ v ?_ ?_ ?_
  · simp [lp.norm_single]
  · intro m
    have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
    rw [norm_smul, norm_div, norm_one, RCLike.norm_ofReal, abs_of_pos hpos,
      norm_constructionPartialSum]
    exact le_of_eq (one_div_mul_cancel (ne_of_gt hpos))
  · have hconst : (fun m : ℕ ↦ ‖v m (lp.single 1 B (1 : 𝕜))‖) = fun _ ↦ (1 : ℝ) := by
      ext m
      have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
      have hne : (harmonicPartial (m + 1) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (ne_of_gt hpos)
      dsimp only [v]
      rw [smul_apply, constructionPartialSum_apply_single_self, smul_eq_mul,
        one_div_mul_cancel hne, norm_one]
    rw [hconst]
    exact tendsto_const_nhds
  · intro x hx
    rw [mem_subseqSummabilityDomain_iff] at hx
    let M : ℝ := ∑' j : ℕ, ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) x‖
    have hlim : Tendsto (fun m : ℕ ↦ M / harmonicPartial (m + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_harmonicPartial_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
    have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
    dsimp only [v]
    rw [smul_apply, smul_eq_mul, norm_mul, norm_div, norm_one,
      RCLike.norm_ofReal, abs_of_pos hpos, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
    calc
      ‖constructionPartialSum 𝕜 B (m + 1) x‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) x‖ := by
        rw [constructionPartialSum, sum_apply]
        exact norm_sum_le _ _
      _ ≤ M := hx.sum_le_tsum (Finset.range (m + 1)) (fun _ _ ↦ norm_nonneg _)

/-- **Proposition 2.1**: on $E_0 = \ell_1([\mathbb{N}]^\infty)$,
`constructionSeq 𝕜` is a normalized weakly null sequence satisfying
$\mathrm{dist}(e_B, D_B(y^*)) = 1$ for every $B \in [\mathbb{N}]^\infty$. -/
theorem prop_construction (𝕜 : Type*) [RCLike 𝕜] :
    (∀ n : ℕ, ‖constructionSeq 𝕜 n‖ = 1) ∧
      Tendsto
        (fun n : ℕ ↦
          toWeakSpace 𝕜 (StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) (constructionSeq 𝕜 n))
        atTop (𝓝 0) ∧
      ∀ B : InfNatSubsets,
        Metric.infDist (lp.single 1 B (1 : 𝕜))
          (subseqSummabilityDomain (constructionSeq 𝕜) B :
            Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) = 1 :=
  ⟨norm_constructionSeq, tendsto_toWeakSpace_constructionSeq_zero 𝕜,
    infDist_single_subseqSummabilityDomain_constructionSeq 𝕜⟩

end Construction

end Papers.arxiv_2609_17432

end
