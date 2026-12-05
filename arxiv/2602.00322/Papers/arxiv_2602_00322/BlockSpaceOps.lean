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

public import Papers.arxiv_2602_00322.BlockSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Block-Space Embeddings, Density, and Testing Lemmas

This module develops embeddings into the block space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$,
density of finitely supported sequences, the local extension-by-zero operator (Lemma 7.12), and
duality testing criteria for $\ell^{r'}$ membership (Lemma 7.13) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_00322.BlockSpace.ofDyadicBlock`,
  `Papers.arxiv_2602_00322.BlockSpace.unitVec`,
  `Papers.arxiv_2602_00322.BlockSpace.ofFinitelySupported`,
  `Papers.arxiv_2602_00322.BlockSpace.ofLp`: embeddings into $\mathrm{h}^{p'}_{q', r'}$.
* `Papers.arxiv_2602_00322.BlockSpace.hasSum_blockDecomposition` and
  `Papers.arxiv_2602_00322.BlockSpace.denseRange_ofFinitelySupported`: norm convergence of block
  decompositions and density of $c_{00}(\mathbb{Z})$ for $r' < \infty$.
* `Papers.arxiv_2602_00322.BlockSpace.extByZeroCLM` and
  `Papers.arxiv_2602_00322.BlockSpace.norm_extByZeroCLM_le`: local extension-by-zero operator.
* `Papers.arxiv_2602_00322.memℓp_conj_of_forall_finsupp_sum_le` and
  `Papers.arxiv_2602_00322.testing_to_lrp_nat`: testing-inequality membership criteria.

## Source correspondence

* Section 6.1 (Remark 6.3, $\ell^{r'} \subset \mathrm{h}^{p'}_{q', r'}$):
  `BlockSpace.ofLp`.
* Appendix:
  - Local embedding (Lemma 7.12): `BlockSpace.extByZeroCLM`,
    `BlockSpace.norm_extByZeroCLM_le`.
  - Testing inequality (Lemma 7.13):
    `memℓp_conj_of_forall_finsupp_sum_le`, `testing_to_lrp_nat`.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

namespace BlockSpace

/-! ### Section 5: Elementary embeddings, finitely supported sequences, and local extension -/

section Embeddings

section BlockEmbeddings

variable {p' q' r' : ℝ≥0∞}

theorem memBlockSpace_of_isDyadicBlock {j : ℕ} {k : ℤ} {a : ℤ → ℝ}
    (ha : IsDyadicBlock p' q' j k a) : MemBlockSpace p' q' r' a := by
  classical
  let lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r' := lp.single r' (j, k) (1 : ℝ)
  let blk : ℕ × ℤ → ℤ → ℝ := fun jk ↦ if jk = (j, k) then a else 0
  refine ⟨lam, blk, fun jk ↦ ?_, fun m ↦ ?_⟩
  · dsimp only [blk]; split_ifs with h
    · subst h; exact ha
    · exact IsDyadicBlock.zero jk.1 jk.2
  · have hterm : ∀ jk : ℕ × ℤ, lam jk * blk jk m = if jk = (j, k) then a m else 0 := by
      intro jk
      dsimp only [lam, blk]
      by_cases h : jk = (j, k)
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right h,
          lp.single_apply_ne (E := fun _ : ℕ × ℤ ↦ ℝ) r' (j, k) (1 : ℝ) h, zero_mul]
    simpa only [hterm] using hasSum_ite_eq (j, k) (a m)

/-- A single dyadic $(q', p')$-block $a$ on $I(j, k)$ defines an element of
$\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ with norm at most $1$. -/
def ofDyadicBlock {j : ℕ} {k : ℤ} {a : ℤ → ℝ} (ha : IsDyadicBlock p' q' j k a) :
    BlockSpace p' q' r' :=
  ⟨a, memBlockSpace_of_isDyadicBlock ha⟩

/-- Coordinate evaluation of `ofDyadicBlock ha`. -/
@[simp, grind =]
theorem ofDyadicBlock_apply {j : ℕ} {k : ℤ} {a : ℤ → ℝ} (ha : IsDyadicBlock p' q' j k a)
    (m : ℤ) : ofDyadicBlock (r' := r') ha m = a m := rfl

variable [Fact (1 ≤ p')]

theorem isDyadicBlock_unitSeq (m : ℤ) :
    IsDyadicBlock p' q' 0 m (unitSeq m) := by
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · have hm : l ≠ m := by simpa only [dyadicInterval_zero, Finset.mem_singleton] using hl
    exact unitSeq_of_ne hm
  · have hm0 : m ∈ dyadicInterval 0 m := by rw [dyadicInterval_zero, Finset.mem_singleton]
    have hcard : ((dyadicInterval 0 m).card : ℝ) = 1 := by
      rw [card_dyadicInterval, pow_zero, Nat.cast_one]
    have hslice : ‖localLpSlice p' 0 m (unitSeq m)‖ = 1 := by
      have hloc : localLpSlice p' 0 m (unitSeq m) =
          lp.single (E := fun _ : dyadicInterval 0 m ↦ ℝ) p' ⟨m, hm0⟩ (1 : ℝ) := by
        ext ⟨l, hl⟩
        by_cases hlm : l = m
        · subst hlm; simp [unitSeq_self]
        · have hne : (⟨l, hl⟩ : dyadicInterval 0 m) ≠ ⟨m, hm0⟩ :=
            fun h ↦ hlm (congr_arg Subtype.val h)
          rw [localLpSlice_apply, unitSeq_of_ne hlm,
            lp.single_apply_ne (E := fun _ : dyadicInterval 0 m ↦ ℝ) p' ⟨m, hm0⟩ (1 : ℝ) hne]
      rw [hloc, lp.norm_single (E := fun _ : dyadicInterval 0 m ↦ ℝ)
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p'))]
      simp
    rw [hslice, hcard, Real.one_rpow]

/-- Standard basis vector $e_m$ as an element of `BlockSpace p' q' r'`. -/
def unitVec (m : ℤ) : BlockSpace p' q' r' :=
  ofDyadicBlock (p' := p') (q' := q') (r' := r') (j := 0) (k := m) (isDyadicBlock_unitSeq m)

/-- Coordinate evaluation of `unitVec m`. -/
@[simp, grind =]
theorem unitVec_apply (m l : ℤ) :
    (unitVec (p' := p') (q' := q') (r' := r') m) l = unitSeq m l := rfl

variable [Fact (1 ≤ r')]

omit [Fact (1 ≤ p')] in
theorem memℓp_zero_row (b : lp (fun _ : ℤ ↦ ℝ) r') :
    Memℓp (fun jk : ℕ × ℤ ↦ if jk.1 = 0 then b jk.2 else 0) r' := by
  let f : ℤ → ℕ × ℤ := fun k ↦ (0, k)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.1 h).2
  rcases r'.trichotomy with hr0 | hrtop | hrpos
  · exact absurd hr0 (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne'
  · subst hrtop
    rw [memℓp_infty_iff]
    obtain ⟨C, hC⟩ := (lp.memℓp b).bddAbove
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨⟨j, k⟩, rfl⟩
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, Real.norm_eq_abs]
      exact (hC ⟨k, rfl⟩).trans (le_max_left C 0)
    · simp [hj]
  · have hsum : Summable fun k : ℤ ↦ |b k| ^ r'.toReal := by
      simpa only [Real.norm_eq_abs] using (lp.memℓp b).summable hrpos
    have hg : Summable fun jk : ℕ × ℤ ↦
        |(if jk.1 = 0 then b jk.2 else 0)| ^ r'.toReal := by
      have hvan : ∀ jk : ℕ × ℤ, jk ∉ Set.range f →
          |(if jk.1 = 0 then b jk.2 else 0)| ^ r'.toReal = 0 := by
        rintro ⟨j, k⟩ hnot
        have hj : j ≠ 0 := fun h ↦ hnot ⟨k, Prod.ext h.symm rfl⟩
        simp [hj, Real.zero_rpow hrpos.ne']
      exact (hf.summable_iff hvan).mp (hsum.congr fun k ↦ by simp [f])
    exact memℓp_gen (by simpa only [Real.norm_eq_abs] using hg)

theorem isBlockDecomposition_zero_row (b : lp (fun _ : ℤ ↦ ℝ) r') :
    IsBlockDecomposition p' q' r' (⇑b)
      ⟨fun jk ↦ if jk.1 = 0 then b jk.2 else 0, memℓp_zero_row b⟩
      (fun jk ↦ if jk.1 = 0 then unitSeq jk.2 else 0) := by
  classical
  refine ⟨fun jk ↦ ?_, fun m ↦ ?_⟩
  · dsimp only; split_ifs with hj
    · rw [hj]
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · have hm : l ≠ jk.2 := by simpa only [dyadicInterval_zero, Finset.mem_singleton] using hl
        exact unitSeq_of_ne hm
      · have hm0 : jk.2 ∈ dyadicInterval 0 jk.2 := by
          rw [dyadicInterval_zero, Finset.mem_singleton]
        have hcard : ((dyadicInterval 0 jk.2).card : ℝ) = 1 := by
          rw [card_dyadicInterval, pow_zero, Nat.cast_one]
        have hslice : ‖localLpSlice p' 0 jk.2 (unitSeq jk.2)‖ = 1 := by
          have hloc : localLpSlice p' 0 jk.2 (unitSeq jk.2) =
              lp.single (E := fun _ : dyadicInterval 0 jk.2 ↦ ℝ) p' ⟨jk.2, hm0⟩ (1 : ℝ) := by
            ext ⟨l, hl⟩
            by_cases hlm : l = jk.2
            · subst hlm; simp [unitSeq_self]
            · have hne : (⟨l, hl⟩ : dyadicInterval 0 jk.2) ≠ ⟨jk.2, hm0⟩ :=
                fun h ↦ hlm (congr_arg Subtype.val h)
              rw [localLpSlice_apply, unitSeq_of_ne hlm,
                lp.single_apply_ne (E := fun _ : dyadicInterval 0 jk.2 ↦ ℝ) p' ⟨jk.2, hm0⟩
                  (1 : ℝ) hne]
          rw [hloc, lp.norm_single (E := fun _ : dyadicInterval 0 jk.2 ↦ ℝ)
            (zero_lt_one.trans_le (Fact.out : 1 ≤ p'))]
          simp
        rw [hslice, hcard, Real.one_rpow]
    · exact IsDyadicBlock.zero jk.1 jk.2
  · have hterm : ∀ jk : ℕ × ℤ,
        (⟨fun jk ↦ if jk.1 = 0 then b jk.2 else 0, memℓp_zero_row (r' := r') b⟩ :
          lp (fun _ : ℕ × ℤ ↦ ℝ) r') jk *
          (if jk.1 = 0 then unitSeq jk.2 else 0) m =
          if jk = (0, m) then b m else 0 := by
      rintro ⟨j, k⟩
      have hj_eq : (⟨fun jk ↦ if jk.1 = 0 then b jk.2 else 0,
          memℓp_zero_row (r' := r') b⟩ :
          lp (fun _ : ℕ × ℤ ↦ ℝ) r') (j, k) = if j = 0 then b k else 0 := rfl
      rw [hj_eq]
      dsimp only
      by_cases hj : j = 0 <;> by_cases hk : k = m
      · subst hj hk; simp [unitSeq_self]
      · subst hj; simp [unitSeq_of_ne (Ne.symm hk), hk]
      · simp [hj]
      · simp [hj]
    simpa only [hterm] using hasSum_ite_eq (0, m) (b m)

end BlockEmbeddings

variable {p' q' r' : ℝ≥0∞} [Fact (1 ≤ r')]

/-- Norm bound `‖ofDyadicBlock ha‖ ≤ 1`. -/
theorem norm_ofDyadicBlock_le_one {j : ℕ} {k : ℤ} {a : ℤ → ℝ}
    (ha : IsDyadicBlock p' q' j k a) : ‖ofDyadicBlock (r' := r') ha‖ ≤ 1 := by
  classical
  let lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r' := lp.single r' (j, k) (1 : ℝ)
  let blk : ℕ × ℤ → ℤ → ℝ := fun jk ↦ if jk = (j, k) then a else 0
  have hdec : IsBlockDecomposition p' q' r' (ofDyadicBlock (r' := r') ha) lam blk := by
    refine ⟨fun jk ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [blk]; split_ifs with h
      · subst h; exact ha
      · exact IsDyadicBlock.zero jk.1 jk.2
    · have hterm : ∀ jk : ℕ × ℤ, lam jk * blk jk m = if jk = (j, k) then a m else 0 := by
        intro jk; dsimp only [lam, blk]
        by_cases h : jk = (j, k)
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right h,
            lp.single_apply_ne (E := fun _ : ℕ × ℤ ↦ ℝ) r' (j, k) (1 : ℝ) h, zero_mul]
      change HasSum (fun jk : ℕ × ℤ ↦ lam jk * blk jk m) (a m)
      simpa only [hterm] using hasSum_ite_eq (j, k) (a m)
  have hnorm := norm_le_of_isBlockDecomposition hdec
  have hlam : ‖lam‖ = 1 := by
    simpa [lam] using
      lp.norm_single (E := fun _ : ℕ × ℤ ↦ ℝ) (zero_lt_one.trans_le (Fact.out : 1 ≤ r')) (j, k)
        (1 : ℝ)
  exact hnorm.trans_eq hlam

variable [Fact (1 ≤ p')]

/-- Norm bound `‖unitVec m‖ ≤ 1`. -/
theorem norm_unitVec_le_one (m : ℤ) :
    ‖unitVec (p' := p') (q' := q') (r' := r') m‖ ≤ 1 :=
  norm_ofDyadicBlock_le_one _

/-- A finitely supported sequence `f : finitelySupportedSeq` viewed in `BlockSpace p' q' r'`. -/
def ofFinitelySupported (f : finitelySupportedSeq) : BlockSpace p' q' r' :=
  let s : Finset ℤ := (mem_finitelySupportedSeq_iff_support_finite.mp f.2).toFinset
  ∑ m ∈ s, (f.1 m) • unitVec m

/-- Coordinate evaluation of `ofFinitelySupported f`. -/
@[simp, grind =]
theorem ofFinitelySupported_apply (f : finitelySupportedSeq) (m : ℤ) :
    ofFinitelySupported (p' := p') (q' := q') (r' := r') f m = f.1 m := by
  classical
  let s : Finset ℤ := (mem_finitelySupportedSeq_iff_support_finite.mp f.2).toFinset
  change (∑ n ∈ s, (f.1 n) • unitVec (p' := p') (q' := q') (r' := r') n) m = f.1 m
  rw [sum_apply]
  by_cases hm : m ∈ s
  · rw [Finset.sum_eq_single m]
    · simp [unitVec_apply, unitSeq_self]
    · intro n _ hnm; simp [unitVec_apply, unitSeq_of_ne (Ne.symm hnm)]
    · intro hnot; exact False.elim (hnot hm)
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hm ((mem_finitelySupportedSeq_iff_support_finite.mp f.2).mem_toFinset.mpr
        (Ne.symm hne))
    · intro n hn
      have hnm : m ≠ n := fun h ↦ hm (h ▸ hn)
      simp [unitVec_apply, unitSeq_of_ne hnm]

/-- `ofFinitelySupported` is linear on `finitelySupportedSeq`. -/
def ofFinitelySupportedLM : finitelySupportedSeq →ₗ[ℝ] BlockSpace p' q' r' where
  toFun := ofFinitelySupported
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp

/-- Evaluation of `ofFinitelySupportedLM`. -/
@[simp, grind =]
theorem ofFinitelySupportedLM_apply (f : finitelySupportedSeq) :
    ofFinitelySupportedLM (p' := p') (q' := q') (r' := r') f = ofFinitelySupported f := rfl

variable [Fact (1 ≤ q')] [Fact (q' < p')]

/-- A sequence $b \in \ell^{r'}(\mathbb{Z})$ gives a $(q', p')$-block decomposition on scale
$j = 0$, yielding the continuous embedding
$\ell^{r'}(\mathbb{Z}) \hookrightarrow \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ with norm $\le 1$. -/
def ofLp : lp (fun _ : ℤ ↦ ℝ) r' →L[ℝ] BlockSpace p' q' r' :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        ⟨b, ⟨fun jk ↦ if jk.1 = 0 then b jk.2 else 0, memℓp_zero_row b⟩,
          (fun jk ↦ if jk.1 = 0 then unitSeq jk.2 else 0),
          isBlockDecomposition_zero_row b⟩
      map_add' := by intro _ _; ext _; rfl
      map_smul' := by intro _ _; ext _; rfl }
    1
    (fun b ↦ by
      classical
      let lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r' :=
        ⟨fun jk ↦ if jk.1 = 0 then b jk.2 else 0, memℓp_zero_row b⟩
      have hnorm_lam : ‖lam‖ ≤ ‖b‖ := by
        have hr0 : r' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne'
        rcases eq_or_ne r' ∞ with rfl | hr_top
        · refine lp.norm_le_of_forall_le (norm_nonneg b) ?_
          rintro ⟨j, k⟩
          dsimp only [lam]
          by_cases hj : j = 0
          · simp only [hj, ↓reduceIte]
            exact lp.norm_apply_le_norm hr0 b k
          · simp [hj, norm_nonneg]
        · have hr_pos : 0 < r'.toReal := ENNReal.toReal_pos hr0 hr_top
          refine lp.norm_le_of_forall_sum_le hr_pos (norm_nonneg b) fun s ↦ ?_
          let s0 : Finset ℤ := s.preimage (fun k : ℤ ↦ (0, k))
            (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).2)
          have hsum_le : ∑ jk ∈ s, ‖lam jk‖ ^ r'.toReal ≤ ∑ k ∈ s0, ‖b k‖ ^ r'.toReal := by
            have hpre : ∑ k ∈ s0, ‖lam (0, k)‖ ^ r'.toReal =
                ∑ jk ∈ s, ‖lam jk‖ ^ r'.toReal := by
              refine Finset.sum_preimage (fun k : ℤ ↦ (0, k)) s
                (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).2) (fun jk ↦ ‖lam jk‖ ^ r'.toReal) ?_
              rintro ⟨j, k⟩ _ hnot
              have hj : j ≠ 0 := fun h ↦ hnot ⟨k, Prod.ext h.symm rfl⟩
              simp [lam, hj, Real.zero_rpow hr_pos.ne']
            rw [← hpre]
            refine Finset.sum_le_sum fun k _ ↦ le_rfl
          exact hsum_le.trans (lp.sum_rpow_le_norm_rpow hr_pos b s0)
      simpa only [one_mul] using
        (norm_le_of_isBlockDecomposition (isBlockDecomposition_zero_row (p' := p') (q' := q')
          b)).trans hnorm_lam)

/-- Coordinate evaluation of `BlockSpace.ofLp b`. -/
@[simp, grind =]
theorem ofLp_apply (b : lp (fun _ : ℤ ↦ ℝ) r') (m : ℤ) :
    ofLp (p' := p') (q' := q') b m = b m := rfl

/-- Norm bound `‖BlockSpace.ofLp‖ ≤ 1`. -/
theorem norm_ofLp_le_one :
    ‖(ofLp : lp (fun _ : ℤ ↦ ℝ) r' →L[ℝ] BlockSpace p' q' r')‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every element of `BlockSpace p' q' r'` is the limit of finite partial sums of its
block decomposition, when $r' < \infty$. -/
theorem hasSum_blockDecomposition {x : BlockSpace p' q' r'}
    {lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a : ℕ × ℤ → ℤ → ℝ}
    (hdec : IsBlockDecomposition p' q' r' x lam a) (hr' : r' ≠ ∞) :
    HasSum (fun jk : ℕ × ℤ ↦ lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) x := by
  have hr_pos : 0 < r'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne' hr'
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have htail : ∀ F : Finset (ℕ × ℤ),
      ‖(∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) - x‖ ≤
        (∑' jk : {jk : ℕ × ℤ // jk ∉ F}, |lam jk| ^ r'.toReal) ^ (1 / r'.toReal) := by
    intro F
    let lamF : lp (fun _ : ℕ × ℤ ↦ ℝ) r' :=
      ⟨fun jk ↦ if jk ∈ F then 0 else lam jk, by
        refine (lp.memℓp lam).mono' fun jk ↦ ?_
        split_ifs <;> simp [Real.norm_eq_abs]⟩
    have hdec_diff : IsBlockDecomposition p' q' r'
        ⇑(x - ∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) lamF a := by
      refine ⟨hdec.1, fun m ↦ ?_⟩
      have hhas := hdec.2 m
      have hfin : HasSum (fun jk : ℕ × ℤ ↦ if jk ∈ F then lam jk * a jk m else 0)
          ((∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) m) := by
        have hs : (∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) m =
            ∑ jk ∈ F, lam jk * a jk m := by
          simp [sum_apply, smul_apply, ofDyadicBlock_apply]
        rw [hs]
        have hzero_out : ∀ jk ∉ F, (if jk ∈ F then lam jk * a jk m else 0) = 0 :=
          fun jk hjk ↦ ite_eq_right hjk
        simpa only [Finset.sum_congr rfl fun jk hjk ↦ ite_eq_left hjk] using
          hasSum_sum_of_ne_finset_zero hzero_out
      have hsub := hhas.sub hfin
      refine hsub.congr_fun fun jk ↦ ?_
      dsimp only [lamF]; split_ifs <;> simp
    have hnorm_lamF : ‖lamF‖ =
        (∑' jk : {jk : ℕ × ℤ // jk ∉ F}, |lam jk| ^ r'.toReal) ^ (1 / r'.toReal) := by
      rw [lp.norm_eq_tsum_rpow hr_pos]
      congr 1
      have hsum_lamF : Summable fun jk : ℕ × ℤ ↦ ‖lamF jk‖ ^ r'.toReal :=
        (lp.memℓp lamF).summable hr_pos
      have hcomp := hsum_lamF.sum_add_tsum_compl (s := F)
      have h0 : ∑ jk ∈ F, ‖lamF jk‖ ^ r'.toReal = 0 := Finset.sum_eq_zero fun jk hjk ↦ by
        simp [lamF, hjk, Real.zero_rpow hr_pos.ne']
      rw [h0, zero_add] at hcomp
      rw [← hcomp]
      refine tsum_congr fun jk ↦ ?_
      have hval : ‖lamF jk.1‖ ^ r'.toReal = |lam jk.1| ^ r'.toReal := by
        have hnot : jk.1 ∉ F := jk.2
        have hcoe : lamF jk.1 = 0 + lam jk.1 := by
          change (if jk.1 ∈ F then 0 else lam jk.1) = 0 + lam jk.1
          rw [ite_eq_right hnot, zero_add]
        have hcoe' : lamF jk.1 = lam jk.1 := by simpa using hcoe
        rw [hcoe', Real.norm_eq_abs]
      exact hval
    calc ‖(∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) - x‖
        = ‖x - ∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)‖ := norm_sub_rev _ _
      _ ≤ ‖lamF‖ := norm_le_of_isBlockDecomposition hdec_diff
      _ = (∑' jk : {jk : ℕ × ℤ // jk ∉ F}, |lam jk| ^ r'.toReal) ^ (1 / r'.toReal) := hnorm_lamF
  have hzero : Tendsto
      (fun F : Finset (ℕ × ℤ) ↦
        (∑' jk : {jk : ℕ × ℤ // jk ∉ F}, |lam jk| ^ r'.toReal) ^ (1 / r'.toReal))
      atTop (𝓝 0) := by
    have ht := (tendsto_tsum_compl_atTop_zero (fun jk : ℕ × ℤ ↦ |lam jk| ^ r'.toReal)).rpow_const
      (Or.inr (div_pos one_pos hr_pos).le)
    rw [Real.zero_rpow (div_pos one_pos hr_pos).ne'] at ht
    exact ht
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htail hzero

/-- Density of finitely supported sequences in $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$
when $r' < \infty$. -/
theorem denseRange_ofFinitelySupported (hr' : r' ≠ ∞) :
    DenseRange (ofFinitelySupported : finitelySupportedSeq → BlockSpace p' q' r') := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨lam, a, hdec⟩ := x.mem
  have hhas := hasSum_blockDecomposition hdec hr'
  have hev : ∀ᶠ F : Finset (ℕ × ℤ) in atTop,
      dist x (∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk)) < ε := by
    simpa [HasSum, dist_comm] using hhas.eventually_mem (Metric.ball_mem_nhds x hε)
  obtain ⟨F, hF⟩ := hev.exists
  let s : Finset ℤ := F.biUnion fun jk ↦ dyadicInterval jk.1 jk.2
  let gfun : ℤ → ℝ := fun m ↦ ∑ jk ∈ F, lam jk * a jk m
  have hgfun_mem : gfun ∈ finitelySupportedSeq := by
    refine mem_finitelySupportedSeq_iff_support_finite.mpr ?_
    refine s.finite_toSet.subset fun m hm ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    by_contra hnot
    push Not at hnot
    apply hm
    refine Finset.sum_eq_zero fun jk hjk ↦ ?_
    rw [(hdec.1 jk).1 m (hnot jk hjk), mul_zero]
  let g : finitelySupportedSeq := ⟨gfun, hgfun_mem⟩
  refine ⟨g, ?_⟩
  have hxeq : ofFinitelySupported (p' := p') (q' := q') (r' := r') g =
      ∑ jk ∈ F, lam jk • ofDyadicBlock (r' := r') (hdec.1 jk) := by
    ext m
    simp [ofFinitelySupported_apply, g, gfun, sum_apply, smul_apply, ofDyadicBlock_apply]
  rw [hxeq]
  exact hF

omit [Fact (1 ≤ q')] [Fact (q' < p')] in
private theorem isDyadicBlock_extByZero (j : ℕ) (k : ℤ)
    (f : lp (fun _ : dyadicInterval j k ↦ ℝ) p') (hf0 : ‖f‖ ≠ 0) :
    let c : ℝ := ‖f‖ * ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal)
    IsDyadicBlock p' q' j k
      (fun m ↦ if hm : m ∈ dyadicInterval j k then c⁻¹ * f ⟨m, hm⟩ else 0) := by
  set c : ℝ := ‖f‖ * ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal)
  have hcard : 0 < ((dyadicInterval j k).card : ℝ) := by
    rw [card_dyadicInterval]; positivity
  have hc_pos : 0 < c :=
    mul_pos (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)) (Real.rpow_pos_of_pos hcard _)
  let a : ℤ → ℝ := fun m ↦ if hm : m ∈ dyadicInterval j k then c⁻¹ * f ⟨m, hm⟩ else 0
  refine ⟨fun m hm ↦ by dsimp [a]; rw [dite_eq_right hm], ?_⟩
  have hloc : localLpSlice p' j k a = c⁻¹ • f := by
    ext ⟨m, hm⟩
    change a m = (c⁻¹ • f) ⟨m, hm⟩
    dsimp only [a]; rw [dite_eq_left hm]; rfl
  rw [hloc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
  calc c⁻¹ * ‖f‖
      = (‖f‖ * ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal))⁻¹ * ‖f‖ := rfl
    _ = ((dyadicInterval j k).card : ℝ) ^ (-(q'⁻¹.toReal - p'⁻¹.toReal)) := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf0, mul_one, ← Real.rpow_neg hcard.le]
    _ ≤ ((dyadicInterval j k).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) := by
          rw [neg_sub]

omit [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')] in
theorem memBlockSpace_extByZero (j : ℕ) (k : ℤ)
    (f : lp (fun _ : dyadicInterval j k ↦ ℝ) p') :
    MemBlockSpace p' q' r' (fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0) := by
  by_cases hf0 : ‖f‖ = 0
  · have hf : f = 0 := norm_eq_zero.mp hf0
    have hzero : (fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0) = 0 := by
      ext m; split_ifs <;> simp [hf]
    rw [hzero]
    exact MemBlockSpace.zero
  · set c : ℝ := ‖f‖ * ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal)
    have hcard : 0 < ((dyadicInterval j k).card : ℝ) := by
      rw [card_dyadicInterval]; positivity
    have hc_pos : 0 < c :=
      mul_pos (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)) (Real.rpow_pos_of_pos hcard _)
    let a : ℤ → ℝ := fun m ↦ if hm : m ∈ dyadicInterval j k then c⁻¹ * f ⟨m, hm⟩ else 0
    have ha_blk : IsDyadicBlock p' q' j k a := isDyadicBlock_extByZero j k f hf0
    have hsm : (fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0) = c • a := by
      ext m; dsimp only [Pi.smul_apply, smul_eq_mul, a]
      split_ifs with hm
      · field_simp [hc_pos.ne']
      · simp
    rw [hsm]
    exact (memBlockSpace_of_isDyadicBlock ha_blk).smul c

/-- Extension by zero of a local $\ell^{p'}(I(j, k))$ sequence to $\mathbb{Z}$ gives a bounded
linear operator $\ell^{p'}(I(j, k)) \to \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ with norm at most
$|I(j, k)|^{1/q' - 1/p'}$ (Lemma A.1 / `\label{lem:local_embedding}`). -/
def extByZeroCLM (j : ℕ) (k : ℤ) :
    lp (fun _ : dyadicInterval j k ↦ ℝ) p' →L[ℝ] BlockSpace p' q' r' :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0,
          memBlockSpace_extByZero j k f⟩
      map_add' := by
        intro f g; ext m
        change (if hm : m ∈ dyadicInterval j k then (f + g) ⟨m, hm⟩ else 0) =
          (if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0) +
            if hm : m ∈ dyadicInterval j k then g ⟨m, hm⟩ else 0
        split_ifs <;> simp
      map_smul' := by
        intro c f; ext m
        change (if hm : m ∈ dyadicInterval j k then (c • f) ⟨m, hm⟩ else 0) =
          c * if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0
        split_ifs <;> simp }
    (((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal))
    (fun f ↦ by
      change ‖(⟨fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0,
          memBlockSpace_extByZero j k f⟩ : BlockSpace p' q' r')‖ ≤
        ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal) * ‖f‖
      by_cases hf0 : ‖f‖ = 0
      · have hf : f = 0 := norm_eq_zero.mp hf0
        have hzero : (⟨fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0,
            memBlockSpace_extByZero j k f⟩ : BlockSpace p' q' r') = 0 := by
          ext m; simp [hf]
        rw [hzero, norm_zero, hf0, mul_zero]
      · set c : ℝ := ‖f‖ * ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal)
        have hcard : 0 < ((dyadicInterval j k).card : ℝ) := by
          rw [card_dyadicInterval]; positivity
        have hc_pos : 0 < c :=
          mul_pos (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)) (Real.rpow_pos_of_pos hcard _)
        let a : ℤ → ℝ := fun m ↦ if hm : m ∈ dyadicInterval j k then c⁻¹ * f ⟨m, hm⟩ else 0
        have ha_blk : IsDyadicBlock p' q' j k a := isDyadicBlock_extByZero j k f hf0
        have hsm : (⟨fun m ↦ if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0,
            memBlockSpace_extByZero j k f⟩ : BlockSpace p' q' r') = c • ofDyadicBlock ha_blk := by
          ext m
          change (if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0) =
            c * if hm : m ∈ dyadicInterval j k then c⁻¹ * f ⟨m, hm⟩ else 0
          split_ifs with hm
          · field_simp [hc_pos.ne']
          · simp
        rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        calc c * ‖ofDyadicBlock (r' := r') ha_blk‖ ≤ c * 1 :=
                mul_le_mul_of_nonneg_left (norm_ofDyadicBlock_le_one ha_blk) hc_pos.le
          _ = ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal) * ‖f‖ := by
                dsimp only [c]; ring)

/-- Coordinate evaluation of `extByZeroCLM j k f`. -/
@[simp, grind =]
theorem extByZeroCLM_apply (j : ℕ) (k : ℤ) (f : lp (fun _ : dyadicInterval j k ↦ ℝ) p')
    (m : ℤ) :
    extByZeroCLM (q' := q') (r' := r') j k f m =
      if hm : m ∈ dyadicInterval j k then f ⟨m, hm⟩ else 0 := rfl

/-- Norm bound `‖extByZeroCLM j k‖ ≤ |I(j, k)|^{1/q' - 1/p'}` (Lemma A.1). -/
theorem norm_extByZeroCLM_le (j : ℕ) (k : ℤ) :
    ‖extByZeroCLM (p' := p') (q' := q') (r' := r') j k‖ ≤
      ((dyadicInterval j k).card : ℝ) ^ (q'⁻¹.toReal - p'⁻¹.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) _

end Embeddings

end BlockSpace

section TestingLemma

theorem memℓp_finsupp {ι : Type*} {r : ℝ≥0∞} (γ : ι →₀ ℝ) : Memℓp (⇑γ) r :=
  (memℓp_zero (γ.hasFiniteSupport)).of_exponent_ge zero_le

private theorem memℓp_of_finset_sum_rpow_le {ι : Type*} {r r' : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hr₁ : 1 < r) (hr' : r' ≠ ∞) (α : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ γ : ι →₀ ℝ,
      |∑ i ∈ γ.support, α i * γ i| ≤ C * ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ι ↦ ℝ) r)‖)
    (s : Finset ι) :
    ∑ i ∈ s, |α i| ^ r'.toReal ≤ C ^ r'.toReal := by
  classical
  have hr'_pos : 0 < r'.toReal :=
    ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero r' r) hr'
  rcases eq_or_ne r' 1 with rfl | hr'_ne1
  · have hr_top : r = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r 1).mpr rfl
    subst hr_top
    simp only [ENNReal.toReal_one, Real.rpow_one]
    let γ : ι →₀ ℝ := Finsupp.onFinset s (fun i ↦ if i ∈ s then if 0 ≤ α i then 1 else -1 else 0)
      fun i hi ↦ by by_contra hnot; simp [hnot] at hi
    have hsupp : γ.support ⊆ s := by
      intro i hi; by_contra hnot; simp [γ, hnot] at hi
    have hsum_eq : ∑ i ∈ γ.support, α i * γ i = ∑ i ∈ s, |α i| := by
      rw [Finset.sum_subset hsupp fun i _ hi ↦ by
        have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [h0]]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [γ, Finsupp.onFinset_apply, ite_eq_left hi]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
    have hnorm_le : ‖(⟨⇑γ, memℓp_finsupp (r := ∞) γ⟩ : lp (fun _ : ι ↦ ℝ) ∞)‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
      change ‖γ i‖ ≤ 1
      dsimp only [γ, Finsupp.onFinset_apply]
      split_ifs <;> norm_num
    have hle : |(∑ i ∈ s, |α i|)| ≤ C := by
      rw [← hsum_eq]
      exact (htest γ).trans (mul_le_of_le_one_right hC hnorm_le)
    rwa [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle
  · have hr_top : r ≠ ∞ := by
      intro htop
      subst htop
      exact hr'_ne1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ r').mp rfl)
    have hconj : r.toReal.HolderConjugate r'.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hr_top hr'
    have hr'_gt1 : 1 < r'.toReal := hconj.symm.lt
    have hr_pos : 0 < r.toReal := hconj.pos
    let S : ℝ := ∑ i ∈ s, |α i| ^ r'.toReal
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    rcases eq_or_lt_of_le hS with hS0 | hS_pos
    · change S ≤ C ^ r'.toReal
      rw [← hS0]; positivity
    · let g : ι → ℝ := fun i ↦
        if i ∈ s then (if 0 ≤ α i then 1 else -1) * |α i| ^ (r'.toReal - 1) else 0
      let γ : ι →₀ ℝ := Finsupp.onFinset s g fun i hi ↦ by
        by_contra hnot; simp [g, hnot] at hi
      have hsupp : γ.support ⊆ s := by
        intro i hi; by_contra hnot; simp [γ, g, hnot] at hi
      have hsum_eq : ∑ i ∈ γ.support, α i * γ i = S := by
        rw [Finset.sum_subset hsupp fun i _ hi ↦ by
          have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp hi
          simp [h0]]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [γ, Finsupp.onFinset_apply, g, ite_eq_left hi]
        have hsign : α i * (if 0 ≤ α i then (1 : ℝ) else -1) = |α i| := by
          split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
        rw [← mul_assoc, hsign]
        by_cases h0 : |α i| = 0
        · simp [h0, Real.zero_rpow hr'_pos.ne']
        · have hpos : 0 < |α i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          conv_lhs => lhs; rw [← Real.rpow_one |α i|]
          rw [← Real.rpow_add hpos, add_sub_cancel]
      have hγ_norm : ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ι ↦ ℝ) r)‖ = S ^ (1 / r.toReal) := by
        rw [lp.norm_eq_tsum_rpow hr_pos, tsum_eq_sum (s := s) fun i hi ↦ by
          have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hi (hsupp hmem)
          change ‖γ i‖ ^ r.toReal = 0
          simp [h0, Real.zero_rpow hr_pos.ne']]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hgi : |γ i| = |α i| ^ (r'.toReal - 1) := by
          simp only [γ, Finsupp.onFinset_apply, g, ite_eq_left hi, abs_mul]
          have hsign_abs : |(if 0 ≤ α i then (1 : ℝ) else -1)| = 1 := by
            split_ifs <;> norm_num
          rw [hsign_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        change ‖γ i‖ ^ r.toReal = |α i| ^ r'.toReal
        rw [Real.norm_eq_abs, hgi, ← Real.rpow_mul (abs_nonneg _),
          show (r'.toReal - 1) * r.toReal = r'.toReal by
            have := hconj.symm.sub_one_mul_conj
            exact this]
      have hle := htest γ
      rw [hsum_eq, abs_of_pos hS_pos, hγ_norm] at hle
      have hS_pow : S ^ (1 / r'.toReal) ≤ C := by
        have hmul : S * S ^ (-(1 / r.toReal)) ≤ C := by
          calc S * S ^ (-(1 / r.toReal))
              ≤ (C * S ^ (1 / r.toReal)) * S ^ (-(1 / r.toReal)) :=
                  mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hS_pos.le _)
            _ = C * (S ^ (1 / r.toReal) * S ^ (-(1 / r.toReal))) := mul_assoc _ _ _
            _ = C := by
                  rw [← Real.rpow_add hS_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        have hexp : 1 + -(1 / r.toReal) = 1 / r'.toReal := by
          have := hconj.inv_add_inv_eq_one
          linarith [one_div r.toReal, one_div r'.toReal]
        have hne : 1 + -(1 / r.toReal) ≠ 0 := by rw [hexp]; exact (one_div_pos.mpr hr'_pos).ne'
        rwa [← Real.rpow_one_add' hS_pos.le hne, hexp] at hmul
      calc S = (S ^ (1 / r'.toReal)) ^ r'.toReal := by
            rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
        _ ≤ C ^ r'.toReal := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hS_pow hr'_pos.le

/-- Duality testing lemma on arbitrary index sets (Lemma A.2 / `\label{lem:testing_to_lrp}`):
if $1 < r \le \infty$ with Hölder conjugate $r'$ and $\alpha : \iota \to \mathbb{R}$ satisfies
$\left|\sum_{i \in F} \alpha_i \gamma_i\right| \le C \|\gamma\|_{\ell^r}$ for every finitely
supported $\gamma$, then $\alpha \in \ell^{r'}(\iota)$ with $r'$-norm bounded by $C$. -/
theorem memℓp_conj_of_forall_finsupp_sum_le {ι : Type*} {r r' : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hr₁ : 1 < r) (α : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ γ : ι →₀ ℝ,
      |∑ i ∈ γ.support, α i * γ i| ≤ C * ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ι ↦ ℝ) r)‖) :
    ∃ hα : Memℓp α r', ‖(⟨α, hα⟩ : lp (fun _ : ι ↦ ℝ) r')‖ ≤ C := by
  have hr' : r' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r' r).2 hr₁).ne
  have hr'_pos : 0 < r'.toReal :=
    ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero r' r) hr'
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖α i‖ ^ r'.toReal ≤ C ^ r'.toReal := fun s ↦ by
    simpa only [Real.norm_eq_abs] using memℓp_of_finset_sum_rpow_le hr₁ hr' α hC htest s
  refine ⟨memℓp_gen' hfin, ?_⟩
  exact lp.norm_le_of_forall_sum_le hr'_pos hC fun s ↦ hfin s

/-- Specialized $\mathbb{N}$-indexed version of Lemma A.2 (`testing_to_lrp_nat`):
if $1 < r \le \infty$ with Hölder conjugate $r'$ and $\left|\sum_{k=0}^N \alpha_k \gamma_k\right|
\le C \|\gamma\|_{\ell^r}$ for all $N$ and $\gamma$, then $\alpha \in \ell^{r'}(\mathbb{N})$
with $\|\alpha\|_{\ell^{r'}} \le C$. -/
theorem testing_to_lrp_nat {r r' : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ r')] [r.HolderConjugate r']
    (hr₁ : 1 < r) (α : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ (N : ℕ) (γ : ℕ → ℝ),
      |∑ k ∈ Finset.range (N + 1), α k * γ k| ≤
        C * ‖(⟨fun k ↦ if k ≤ N then γ k else 0,
          (memℓp_zero ((Set.finite_le_nat N).subset fun k hk ↦ by
            simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hk
            exact hk.1)).of_exponent_ge zero_le⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖) :
    ∃ hα : Memℓp α r', ‖(⟨α, hα⟩ : lp (fun _ : ℕ ↦ ℝ) r')‖ ≤ C := by
  refine memℓp_conj_of_forall_finsupp_sum_le hr₁ α hC fun γ ↦ ?_
  by_cases hne : γ.support.Nonempty
  · let N : ℕ := γ.support.max' hne
    have hsub : γ.support ⊆ Finset.range (N + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' γ.support k hk))
    have hsum_eq : ∑ k ∈ γ.support, α k * γ k = ∑ k ∈ Finset.range (N + 1), α k * γ k := by
      refine Finset.sum_subset hsub fun k _ hk ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
    have hlp_eq :
        (⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ ↦ ℝ) r) =
        ⟨fun k ↦ if k ≤ N then γ k else 0,
          (memℓp_zero ((Set.finite_le_nat N).subset fun k hk ↦ by
            simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hk
            exact hk.1)).of_exponent_ge zero_le⟩ := by
      ext k
      change γ k = if k ≤ N then γ k else 0
      by_cases hk : k ≤ N
      · simp [hk]
      · have hnot : k ∉ γ.support := fun hmem ↦ hk (Finset.le_max' γ.support k hmem)
        simp [hk, Finsupp.notMem_support_iff.mp hnot]
    rw [hsum_eq, hlp_eq]
    exact htest N γ
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.sum_empty, abs_zero]
    exact mul_nonneg hC (norm_nonneg _)

end TestingLemma

end Papers.arxiv_2602_00322
