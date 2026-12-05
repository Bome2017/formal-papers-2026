module

public import Mathlib.Probability.ProductMeasure

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Vertex Space, Product Coin-Flip Measure, and Rationally Independent Cantor Set

This module formalizes the sequence-space, product-measure, and Cantor-set foundations for the
counterexample in Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time Markov process
without wide-sense regenerative structure* (`arXiv:2608.15344`):

1. The vertex space $\mathcal{V} = \{0, 1\}^{\mathbb{N}}$ (`VertexSpace`), the coordinate
   interleaving homeomorphism `interleave : VertexSpace × VertexSpace ≃ₜ VertexSpace`, the fair
   coin-flip law `fairBoolMeasure` on `Bool`, and the atomless infinite product measure
   `vertexMeasure` on `VertexSpace`.
2. An elementary recursive construction of nested dyadic compact intervals
   $I_\sigma \subseteq [1, 2]$ avoiding all nontrivial integer linear relations, yielding the
   Cantor embedding `cantorEmbed : VertexSpace → ℝ`, the rationally independent Cantor set
   `rationallyIndependentCantorSet ⊆ [1, 2]`, and the homeomorphism
   `cantorHomeomorph : VertexSpace ≃ₜ rationallyIndependentCantorSet`.
3. The directed-edge length assignment `edgeLen : VertexSpace × VertexSpace → ℝ` taking values in
   $[1, 2]$ with pairwise distinct, $\mathbb{Q}$-linearly independent values.

## Main declarations

- `VertexSpace`, `interleave`, `interleave_apply`, `interleave_apply_two_mul`,
  `interleave_apply_two_mul_add_one`, `interleave_symm_apply`, `interleave_symm_apply_fst`,
  `interleave_symm_apply_snd`.
- `fairBoolMeasure`, `fairBoolMeasure_singleton`, `vertexMeasure`, `noAtoms_vertexMeasure`.
- `cantorEmbed`, `cantorEmbed_mem_Icc`, `cantorEmbed_injective`, `continuous_cantorEmbed`,
  `rationallyIndependentCantorSet`, `cantorHomeomorph`,
  `rationallyIndependentCantorSet_subset_Icc`, `linearIndependent_rationallyIndependentCantorSet`.
- `edgeLen`, `edgeLen_mem_Icc`, `one_le_edgeLen`, `edgeLen_le_two`, `continuous_edgeLen`,
  `measurable_edgeLen`, `edgeLen_injective`, `edgeLen_linearIndependent`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{sec_counter}` (Section 2): `VertexSpace`, `interleave`, `fairBoolMeasure`,
    `vertexMeasure`, `noAtoms_vertexMeasure`, `edgeLen`.
  - `\label{sec_cantor}` and `\label{eqn_cantor}` (Section 5): `cantorEmbed`,
    `rationallyIndependentCantorSet`, `cantorHomeomorph`,
    `rationallyIndependentCantorSet_subset_Icc`, `linearIndependent_rationallyIndependentCantorSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

/-! ### Vertex Space, Interleaving, and Fair Product Measure -/

/-- The vertex space $\mathcal{V} = \{0, 1\}^{\mathbb{N}}$ of infinite binary sequences endowed
with the product topology. -/
abbrev VertexSpace := ℕ → Bool

/-- Coordinate interleaving homeomorphism $\mathcal{V}^2 \simeq_t \mathcal{V}$ sending
$((u_0, u_1, \dots), (v_0, v_1, \dots))$ to $(u_0, v_0, u_1, v_1, \dots)$. -/
@[expose] def interleave : VertexSpace × VertexSpace ≃ₜ VertexSpace where
  toFun p k := if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)
  invFun w := (fun n ↦ w (2 * n), fun n ↦ w (2 * n + 1))
  left_inv p := by
    ext n
    · dsimp only
      split_ifs with hk <;> [skip; omega]
      rw [Nat.mul_div_right n (by decide)]
    · dsimp only
      split_ifs with hk <;> [omega; skip]
      rw [Nat.mul_add_div (by decide : 0 < 2)]
      rfl
  right_inv w := by
    ext k; dsimp only; split_ifs with hk <;> (congr 1; omega)
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun n ↦ continuous_apply (2 * n)).prodMk
      (continuous_pi fun n ↦ continuous_apply (2 * n + 1))

theorem interleave_apply (p : VertexSpace × VertexSpace) (k : ℕ) :
    interleave p k = if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2) := rfl

@[simp]
theorem interleave_apply_two_mul (p : VertexSpace × VertexSpace) (n : ℕ) :
    interleave p (2 * n) = p.1 n := by simp [interleave]

@[simp]
theorem interleave_apply_two_mul_add_one (p : VertexSpace × VertexSpace) (n : ℕ) :
    interleave p (2 * n + 1) = p.2 n := by
  simp [interleave, Nat.mul_add_div (by decide : 0 < 2)]

@[simp]
theorem interleave_symm_apply (w : VertexSpace) :
    interleave.symm w = (fun n ↦ w (2 * n), fun n ↦ w (2 * n + 1)) := rfl

@[simp]
theorem interleave_symm_apply_fst (w : VertexSpace) (n : ℕ) :
    (interleave.symm w).1 n = w (2 * n) := rfl

@[simp]
theorem interleave_symm_apply_snd (w : VertexSpace) (n : ℕ) :
    (interleave.symm w).2 n = w (2 * n + 1) := rfl

/-- Fair coin-flip probability measure $\frac{1}{2}(\delta_{\mathrm{false}} +
\delta_{\mathrm{true}})$ on `Bool`. -/
@[expose] noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

theorem fairBoolMeasure_def :
    fairBoolMeasure =
      (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true := rfl

@[simp]
theorem fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 1 / 2 := by
  cases b <;> simp [fairBoolMeasure]

instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Infinite product coin-flip probability measure $\mu = \bigotimes_{k \ge 0} \mathrm{fair}$ on
`VertexSpace`. -/
@[expose] noncomputable def vertexMeasure : Measure VertexSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)

instance instIsProbabilityMeasureVertexMeasure : IsProbabilityMeasure vertexMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- The product coin-flip measure `vertexMeasure` is atomless: every singleton `{v}` has measure
zero. -/
theorem noAtoms_vertexMeasure : NullSingletonClass vertexMeasure where
  measure_singleton v := by
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun N : ℕ ↦ (1 / 2 : ENNReal) ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine ge_of_tendsto' ht fun N ↦ ?_
    have hsub : ({v} : Set VertexSpace) ⊆ (Finset.range N : Set ℕ).pi (fun i ↦ {v i}) := by
      intro w hw; simp only [mem_singleton_iff] at hw; subst hw; simp
    calc
      vertexMeasure {v} ≤ vertexMeasure ((Finset.range N : Set ℕ).pi (fun i ↦ {v i})) :=
        measure_mono hsub
      _ = ∏ i ∈ Finset.range N, fairBoolMeasure {v i} :=
        Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _
      _ = (1 / 2 : ENNReal) ^ N := by simp

/-! ### Enumeration of Nonzero Finite Integer Vectors -/

private structure NonzeroIntVec where
  dimPred : ℕ
  coeffs : Fin (dimPred + 1) → ℤ
  ne_zero : coeffs ≠ 0

private instance instCountableNonzeroIntVec : Countable NonzeroIntVec :=
  Function.Injective.countable
    (f := fun v : NonzeroIntVec ↦ (⟨v.dimPred, v.coeffs⟩ : Σ d : ℕ, Fin (d + 1) → ℤ))
    (fun a b h ↦ by cases a; cases b; cases h; rfl)

private def defaultNonzeroIntVec : NonzeroIntVec where
  dimPred := 0
  coeffs := fun _ ↦ 1
  ne_zero := fun h ↦ by simpa using congrFun h 0

private noncomputable def tagNonzeroIntVec (v : NonzeroIntVec) : ℕ :=
  Nat.pair ((Encodable.ofCountable NonzeroIntVec).encode v) (v.dimPred + 1)

private theorem tagNonzeroIntVec_injective : Function.Injective tagNonzeroIntVec := fun _ _ h ↦
  (Encodable.ofCountable NonzeroIntVec).encode_injective (Nat.pair_eq_pair.mp h).1

private noncomputable def enumVec (j : ℕ) : NonzeroIntVec := by
  classical
  exact if h : ∃ v : NonzeroIntVec, tagNonzeroIntVec v = j then Classical.choose h
    else defaultNonzeroIntVec

private theorem exists_enumVec_eq (v : NonzeroIntVec) : ∃ j : ℕ, enumVec j = v := by
  classical
  refine ⟨tagNonzeroIntVec v, ?_⟩
  have hex : ∃ w : NonzeroIntVec, tagNonzeroIntVec w = tagNonzeroIntVec v := ⟨v, rfl⟩
  simp only [enumVec, hex, ↓reduceDIte]
  exact tagNonzeroIntVec_injective (Classical.choose_spec hex)

private theorem sum_vec_eq {u w : NonzeroIntVec} (huw : u = w) (f : Fin (w.dimPred + 1) → ℝ) :
    ∑ i : Fin (u.dimPred + 1), (u.coeffs i : ℝ) * f (finCongr (by rw [huw]) i) =
      ∑ i : Fin (w.dimPred + 1), (w.coeffs i : ℝ) * f i := by
  subst huw; rfl

/-! ### Recursive Construction of Rationally Independent Dyadic Intervals -/

private structure DyadicInterval where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

private def DyadicInterval.toSet (I : DyadicInterval) : Set ℝ := Set.Icc I.lo I.hi

private structure LevelData (n : ℕ) where
  intv : (Fin n → Bool) → DyadicInterval
  sub_Icc : ∀ σ, (intv σ).toSet ⊆ Set.Icc 1 2
  disj : Pairwise fun σ τ ↦ Disjoint (intv σ).toSet (intv τ).toSet
  diam : ∀ σ, (intv σ).hi - (intv σ).lo ≤ (1 / 2 : ℝ) ^ n
  avoid : ∀ j ≤ n, ∀ ι : Fin ((enumVec j).dimPred + 1) → (Fin n → Bool),
    Function.Injective ι →
    ∃ δ > 0, ∀ x : Fin ((enumVec j).dimPred + 1) → ℝ,
      (∀ i, x i ∈ (intv (ι i)).toSet) → δ ≤ |∑ i, ((enumVec j).coeffs i : ℝ) * x i|

private theorem exists_mem_Ioo_notMem_finset (a b : ℝ) (hab : a < b) (F : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ F := by
  let f : Fin (F.card + 1) → ℝ := fun k ↦
    a + ((k.1 : ℝ) + 1) * (b - a) / ((F.card : ℝ) + 2)
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hden : (0 : ℝ) < (F.card : ℝ) + 2 := by positivity
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := add_left_cancel hij
    have h2 := mul_right_cancel₀ hba.ne' ((div_left_inj₀ hden.ne').mp h1)
    exact Fin.ext (Nat.cast_injective (add_right_cancel h2))
  have hf_mem : ∀ k : Fin (F.card + 1), f k ∈ Set.Ioo a b := by
    intro k
    have hk1 : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    have hk2 : (k.1 : ℝ) + 1 < (F.card : ℝ) + 2 := by
      have : (k.1 : ℝ) < F.card + 1 := by exact_mod_cast k.2
      linarith
    refine ⟨?_, ?_⟩
    · dsimp [f]; have : 0 < ((k.1 : ℝ) + 1) * (b - a) / ((F.card : ℝ) + 2) := by positivity
      linarith
    · dsimp [f]
      have hdiv : ((k.1 : ℝ) + 1) * (b - a) / ((F.card : ℝ) + 2) < b - a := by
        rw [div_lt_iff₀ hden]; nlinarith
      linarith
  have hnot_sub : ¬ Finset.univ.image f ⊆ F := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_img
  exact ⟨f k, hf_mem k, hy_not⟩

private noncomputable def childOpenBounds (lo hi : ℝ) (b : Bool) : ℝ × ℝ :=
  if b then (lo + 5 * (hi - lo) / 8, lo + 7 * (hi - lo) / 8)
  else (lo + (hi - lo) / 8, lo + 3 * (hi - lo) / 8)

private theorem childOpenBounds_lt {lo hi : ℝ} (hlt : lo < hi) (b : Bool) :
    (childOpenBounds lo hi b).1 < (childOpenBounds lo hi b).2 := by
  dsimp [childOpenBounds]; split_ifs <;> linarith

private theorem childOpenBounds_sub_Ioo {lo hi : ℝ} (hlt : lo < hi) (b : Bool) :
    lo < (childOpenBounds lo hi b).1 ∧ (childOpenBounds lo hi b).2 < hi := by
  dsimp [childOpenBounds]; split_ifs <;> constructor <;> linarith

private theorem childOpenBounds_disjoint {lo hi : ℝ} (hlt : lo < hi) :
    (childOpenBounds lo hi false).2 < (childOpenBounds lo hi true).1 := by
  dsimp [childOpenBounds]; linarith

private theorem exists_child_centers (N : ℕ) (U : Fin N → ℝ × ℝ) (hU : ∀ m, (U m).1 < (U m).2)
    (A : Finset (Fin N → ℤ)) (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ c : Fin N → ℝ, (∀ m, c m ∈ Set.Ioo (U m).1 (U m).2) ∧
      ∀ a ∈ A, ∑ m : Fin N, (a m : ℝ) * c m ≠ 0 := by
  classical
  have hstep : ∀ k ≤ N, ∃ c : Fin N → ℝ,
      (∀ m : Fin N, m.1 < k → c m ∈ Set.Ioo (U m).1 (U m).2) ∧
      ∀ a ∈ A, (∀ m : Fin N, a m ≠ 0 → m.1 < k) → ∑ m : Fin N, (a m : ℝ) * c m ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 0, fun m hm ↦ by omega, fun a ha hsupp ↦ ?_⟩
      exfalso; apply hA a ha; ext m
      by_contra ham; have := hsupp m ham; omega
    | succ k ih =>
      obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := ih (Nat.le_of_succ_le hk)
      let m₀ : Fin N := ⟨k, hk⟩
      let A_act := A.filter fun a ↦ a m₀ ≠ 0 ∧ ∀ m : Fin N, a m ≠ 0 → m.1 < k + 1
      let badVal : (Fin N → ℤ) → ℝ := fun a ↦
        -(∑ m ∈ Finset.univ.erase m₀, (a m : ℝ) * c₀ m) / (a m₀ : ℝ)
      obtain ⟨x₀, hx₀_mem, hx₀_notMem⟩ :=
        exists_mem_Ioo_notMem_finset (U m₀).1 (U m₀).2 (hU m₀) (A_act.image badVal)
      let c : Fin N → ℝ := Function.update c₀ m₀ x₀
      refine ⟨c, ?_, ?_⟩
      · intro m hm
        by_cases hmm₀ : m = m₀
        · subst hmm₀; simpa [c] using hx₀_mem
        · have hmk : m.1 < k := by have : m.1 ≠ k := fun h ↦ hmm₀ (Fin.ext h); omega
          simpa [c, hmm₀] using hc₀_mem m hmk
      · intro a ha hsupp
        by_cases ham₀ : a m₀ = 0
        · have hsupp' : ∀ m : Fin N, a m ≠ 0 → m.1 < k := by
            intro m ham; have := hsupp m ham
            have h2 : m.1 ≠ k := fun h ↦ by apply ham; convert ham₀; exact Fin.ext h
            omega
          have hsum_eq : ∑ m : Fin N, (a m : ℝ) * c m = ∑ m : Fin N, (a m : ℝ) * c₀ m :=
            Finset.sum_congr rfl fun m _ ↦ by
              by_cases hmm₀ : m = m₀
              · subst hmm₀; simp [ham₀]
              · simp [c, hmm₀]
          rw [hsum_eq]; exact hc₀_ne a ha hsupp'
        · have ha_act : a ∈ A_act := Finset.mem_filter.mpr ⟨ha, ham₀, hsupp⟩
          have hne_bad : x₀ ≠ badVal a := fun h ↦
            hx₀_notMem (Finset.mem_image.mpr ⟨a, ha_act, h.symm⟩)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
          have hc_rest : ∑ m ∈ Finset.univ.erase m₀, (a m : ℝ) * c m =
              ∑ m ∈ Finset.univ.erase m₀, (a m : ℝ) * c₀ m :=
            Finset.sum_congr rfl fun m hm ↦ by simp [c, (Finset.mem_erase.mp hm).1]
          rw [show c m₀ = x₀ by simp [c], hc_rest]
          intro heq; apply hne_bad; dsimp [badVal]
          rw [eq_div_iff (Int.cast_ne_zero.mpr ham₀)]; linarith
  obtain ⟨c, hc1, hc2⟩ := hstep N le_rfl
  exact ⟨c, fun m ↦ hc1 m m.2, fun a ha ↦ hc2 a ha fun m _ ↦ m.2⟩

private theorem exists_next_level (n : ℕ) (L : LevelData n) :
    ∃ L' : LevelData (n + 1), ∀ τ, (L'.intv τ).toSet ⊆ (L.intv (Fin.init τ)).toSet := by
  classical
  let e : Fin (2 ^ (n + 1)) ≃ (Fin (n + 1) → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let U : Fin (2 ^ (n + 1)) → ℝ × ℝ := fun m ↦
    childOpenBounds (L.intv (Fin.init (e m))).lo (L.intv (Fin.init (e m))).hi (e m (Fin.last n))
  have hU : ∀ m, (U m).1 < (U m).2 := fun m ↦ childOpenBounds_lt (L.intv _).lt _
  let activePairs : Finset (Σ j : Fin (n + 2),
      {ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool) // Function.Injective ι}) :=
    Finset.univ
  let toCoeffVec : (Σ j : Fin (n + 2),
      {ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool) // Function.Injective ι}) →
      (Fin (2 ^ (n + 1)) → ℤ) := fun p m ↦
    if h : ∃ i, e.symm (p.2.1 i) = m then (enumVec p.1.1).coeffs (Classical.choose h) else 0
  let A : Finset (Fin (2 ^ (n + 1)) → ℤ) := activePairs.image toCoeffVec
  have hA : ∀ a ∈ A, a ≠ 0 := by
    intro a ha; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (enumVec p.1.1).ne_zero
    intro hzero; have hval := congrFun hzero (e.symm (p.2.1 i₀))
    have hex : ∃ i, e.symm (p.2.1 i) = e.symm (p.2.1 i₀) := ⟨i₀, rfl⟩
    simp only [toCoeffVec, hex, ↓reduceDIte] at hval
    rw [p.2.2 (e.symm.injective (Classical.choose_spec hex))] at hval
    exact hi₀ hval
  obtain ⟨c_fin, hc_mem, hc_ne⟩ := exists_child_centers (2 ^ (n + 1)) U hU A hA
  let c : (Fin (n + 1) → Bool) → ℝ := fun τ ↦ c_fin (e.symm τ)
  have hc_sum_ne : ∀ (j : Fin (n + 2))
      (ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool))
      (hinj : Function.Injective ι),
      ∑ i, ((enumVec j.1).coeffs i : ℝ) * c (ι i) ≠ 0 := by
    intro j ι hinj
    let p : Σ j : Fin (n + 2),
        {ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool) // Function.Injective ι} :=
      ⟨j, ⟨ι, hinj⟩⟩
    have hne := hc_ne (toCoeffVec p) (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    have hsum_eq : ∑ m : Fin (2 ^ (n + 1)), (toCoeffVec p m : ℝ) * c_fin m =
        ∑ i, ((enumVec j.1).coeffs i : ℝ) * c (ι i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun i ↦ e.symm (ι i))))]
      · rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj (e.symm.injective h))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [p, toCoeffVec, c]
        have hex' : ∃ i', e.symm (ι i') = e.symm (ι i) := ⟨i, rfl⟩
        simp only [hex', ↓reduceDIte]
        have hcho' : Classical.choose hex' = i :=
          hinj (e.symm.injective (Classical.choose_spec hex'))
        rw [hcho']
      · intro m _ hm
        have hno : ¬ ∃ i, e.symm (ι i) = m := fun ⟨i, hi⟩ ↦
          hm (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        dsimp [p, toCoeffVec]
        simp only [hno, ↓reduceDIte]
        simp
    rwa [← hsum_eq]
  let marginCenter : (Fin (n + 1) → Bool) → ℝ := fun τ ↦
    min (c τ - (U (e.symm τ)).1) ((U (e.symm τ)).2 - c τ)
  let pairSlack : (Σ j : Fin (n + 2),
      {ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool) // Function.Injective ι}) →
      ℝ := fun p ↦
    |∑ i, ((enumVec p.1.1).coeffs i : ℝ) * c (p.2.1 i)| /
      (2 * ∑ i, |((enumVec p.1.1).coeffs i : ℝ)|)
  let slackBound : ℝ :=
    if h : activePairs.Nonempty then activePairs.inf' h pairSlack else 1
  let r : ℝ := min ((1 / 2 : ℝ) ^ (n + 2))
    (min (Finset.univ.inf' Finset.univ_nonempty marginCenter) slackBound)
  have hr_pos : 0 < r := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · rw [Finset.lt_inf'_iff]; intro τ _
      have hm := hc_mem (e.symm τ); exact lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2)
    · dsimp [slackBound]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro p _
        have hnum : 0 < |∑ i, ((enumVec p.1.1).coeffs i : ℝ) * c (p.2.1 i)| :=
          abs_pos.mpr (hc_sum_ne p.1 p.2.1 p.2.2)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (enumVec p.1.1).ne_zero
        have hden : 0 < ∑ i, |((enumVec p.1.1).coeffs i : ℝ)| :=
          Finset.sum_pos' (fun i _ ↦ abs_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr (Int.cast_ne_zero.mpr hi₀)⟩
        dsimp [pairSlack]; positivity
      · norm_num
  have hr_margin : ∀ τ, r ≤ marginCenter τ := fun τ ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ τ)))
  have hr_slack : ∀ p, r ≤ pairSlack p := by
    intro p
    have hne : activePairs.Nonempty := ⟨p, Finset.mem_univ p⟩
    have hs : slackBound ≤ pairSlack p := by
      dsimp [slackBound]; split_ifs; exact Finset.inf'_le _ (Finset.mem_univ p)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans hs)
  let intv' : (Fin (n + 1) → Bool) → DyadicInterval := fun τ ↦ ⟨c τ - r, c τ + r, by linarith⟩
  have hsub_parent : ∀ τ, (intv' τ).toSet ⊆ Set.Ioo (L.intv (Fin.init τ)).lo
      (L.intv (Fin.init τ)).hi := by
    intro τ x hx
    have hm1 := (hr_margin τ).trans (min_le_left _ _)
    have hm2 := (hr_margin τ).trans (min_le_right _ _)
    have hU_sub := childOpenBounds_sub_Ioo (L.intv (Fin.init τ)).lt (τ (Fin.last n))
    have hU_eq : U (e.symm τ) = childOpenBounds (L.intv (Fin.init τ)).lo
        (L.intv (Fin.init τ)).hi (τ (Fin.last n)) := by dsimp [U]; rw [e.apply_symm_apply]
    rw [hU_eq] at hm1 hm2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine
    ⟨{ intv := intv'
       sub_Icc := fun τ x hx ↦ L.sub_Icc (Fin.init τ) (Ioo_subset_Icc_self (hsub_parent τ hx))
       disj := by
         intro τ₁ τ₂ hne
         by_cases hinit : Fin.init τ₁ = Fin.init τ₂
         · rw [Set.disjoint_left]; intro x hx₁ hx₂
           have hlast : τ₁ (Fin.last n) ≠ τ₂ (Fin.last n) := fun hlast ↦
             hne (funext (Fin.lastCases hlast (fun j ↦ congrFun hinit j)))
           have hord : ∀ α β : (Fin (n + 1) → Bool),
               Fin.init α = Fin.init β → α (Fin.last n) = false → β (Fin.last n) = true →
               (intv' α).hi < (intv' β).lo := by
             intro α β hab hα hβ
             have hmα := (hr_margin α).trans (min_le_right _ _)
             have hmβ := (hr_margin β).trans (min_le_left _ _)
             have hUα : U (e.symm α) = childOpenBounds (L.intv (Fin.init α)).lo
                 (L.intv (Fin.init α)).hi false := by dsimp [U]; rw [e.apply_symm_apply, hα]
             have hUβ : U (e.symm β) = childOpenBounds (L.intv (Fin.init α)).lo
                 (L.intv (Fin.init α)).hi true := by dsimp [U]; rw [e.apply_symm_apply, hβ, hab]
             rw [hUα] at hmα; rw [hUβ] at hmβ
             have hgap := childOpenBounds_disjoint (L.intv (Fin.init α)).lt
             dsimp [intv']; linarith
           cases h1 : τ₁ (Fin.last n) <;> cases h2 : τ₂ (Fin.last n)
           · exact hlast (h1.trans h2.symm)
           · have := hord τ₁ τ₂ hinit h1 h2; linarith [hx₁.2, hx₂.1]
           · have := hord τ₂ τ₁ hinit.symm h2 h1; linarith [hx₂.2, hx₁.1]
           · exact hlast (h1.trans h2.symm)
         · exact (L.disj hinit).mono
             (fun x hx ↦ Ioo_subset_Icc_self (hsub_parent τ₁ hx))
             (fun x hx ↦ Ioo_subset_Icc_self (hsub_parent τ₂ hx))
       diam := fun τ ↦ by
         have hr_diam : r ≤ (1 / 2 : ℝ) ^ (n + 2) := min_le_left _ _
         have hpow : (1 / 2 : ℝ) ^ (n + 2) * 2 = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
         dsimp [intv']; linarith
       avoid := fun j hj ι hinj ↦ by
         let p : Σ j : Fin (n + 2),
             {ι : Fin ((enumVec j.1).dimPred + 1) → (Fin (n + 1) → Bool) // Function.Injective ι} :=
           ⟨⟨j, Nat.lt_succ_of_le hj⟩, ⟨ι, hinj⟩⟩
         let S : ℝ := |∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i)|
         let Q : ℝ := ∑ i, |((enumVec j).coeffs i : ℝ)|
         have hS : 0 < S := abs_pos.mpr (hc_sum_ne ⟨j, Nat.lt_succ_of_le hj⟩ ι hinj)
         have hQ : 0 < Q := by
           obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (enumVec j).ne_zero
           exact Finset.sum_pos' (fun i _ ↦ abs_nonneg _)
             ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr (Int.cast_ne_zero.mpr hi₀)⟩
         refine ⟨S / 2, half_pos hS, fun x hx ↦ ?_⟩
         have hdiff : |(∑ i, ((enumVec j).coeffs i : ℝ) * x i) -
             (∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i))| ≤ Q * r := by
           calc
             |(∑ i, ((enumVec j).coeffs i : ℝ) * x i) -
                 (∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i))|
               = |∑ i, ((enumVec j).coeffs i : ℝ) * (x i - c (ι i))| := by
                 rw [← Finset.sum_sub_distrib]
                 exact congrArg abs (Finset.sum_congr rfl fun i _ ↦ by ring)
             _ ≤ ∑ i, |((enumVec j).coeffs i : ℝ) * (x i - c (ι i))| :=
                 Finset.abs_sum_le_sum_abs _ _
             _ = ∑ i, |((enumVec j).coeffs i : ℝ)| * |x i - c (ι i)| :=
                 Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
             _ ≤ ∑ i, |((enumVec j).coeffs i : ℝ)| * r := by
                 refine Finset.sum_le_sum fun i _ ↦ ?_
                 have hxi := hx i; dsimp [intv', DyadicInterval.toSet] at hxi
                 exact mul_le_mul_of_nonneg_left
                   (abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩) (abs_nonneg _)
             _ = Q * r := (Finset.sum_mul _ _ _).symm
         have hQr : Q * r ≤ S / 2 := by
           have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q)).mp (hr_slack p)
           linarith
         have htri : S - |∑ i, ((enumVec j).coeffs i : ℝ) * x i| ≤
             |(∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i)) -
               (∑ i, ((enumVec j).coeffs i : ℝ) * x i)| :=
           abs_sub_abs_le_abs_sub _ _
         have hsymm : |(∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i)) -
             (∑ i, ((enumVec j).coeffs i : ℝ) * x i)| =
             |(∑ i, ((enumVec j).coeffs i : ℝ) * x i) -
               (∑ i, ((enumVec j).coeffs i : ℝ) * c (ι i))| :=
           abs_sub_comm _ _
         linarith },
     fun τ x hx ↦ Ioo_subset_Icc_self (hsub_parent τ hx)⟩

private noncomputable def baseLevelData : LevelData 0 where
  intv _ := ⟨1, 2, by norm_num⟩
  sub_Icc _ := subset_rfl
  disj σ τ hne := (hne (Subsingleton.elim σ τ)).elim
  diam _ := by norm_num
  avoid j hj ι hinj := by
    by_cases hdim : (enumVec j).dimPred = 0
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (enumVec j).ne_zero
      refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      have hi₀' : i₀ = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi₀'
      have hx0 : 1 ≤ x ⟨0, by omega⟩ := (hx ⟨0, by omega⟩).1
      have hsum : ∑ i : Fin ((enumVec j).dimPred + 1), ((enumVec j).coeffs i : ℝ) * x i =
          ((enumVec j).coeffs ⟨0, by omega⟩ : ℝ) * x ⟨0, by omega⟩ := by
        refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin ((enumVec j).dimPred + 1)) ?_
          (fun h ↦ absurd (Finset.mem_univ _) h)
        intro i _ hi; exact absurd (Fin.ext (by omega)) hi
      rw [hsum, abs_mul, abs_of_nonneg (zero_le_one.trans hx0)]
      have hc1 : (1 : ℝ) ≤ |((enumVec j).coeffs ⟨0, by omega⟩ : ℝ)| := by
        exact_mod_cast Int.one_le_abs hi₀
      nlinarith
    · exfalso
      have hcard := Fintype.card_le_of_injective ι hinj
      have h0 : Fintype.card (Fin 0 → Bool) = 1 := by decide
      rw [Fintype.card_fin, h0] at hcard
      omega

private noncomputable def levelData : (n : ℕ) → LevelData n
  | 0 => baseLevelData
  | n + 1 => (exists_next_level n (levelData n)).choose

private theorem levelData_sub_succ (n : ℕ) (τ : Fin (n + 1) → Bool) :
    ((levelData (n + 1)).intv τ).toSet ⊆ ((levelData n).intv (Fin.init τ)).toSet :=
  (exists_next_level n (levelData n)).choose_spec τ

/-! ### Rationally Independent Cantor Set and Edge Lengths -/

private def prefixFin (v : VertexSpace) (n : ℕ) : Fin n → Bool := fun i ↦ v i.1

private theorem levelData_lo_mono (v : VertexSpace) :
    Monotone (fun n : ℕ ↦ ((levelData n).intv (prefixFin v n)).lo) :=
  monotone_nat_of_le_succ fun n ↦
    (levelData_sub_succ n (prefixFin v (n + 1))
      (left_mem_Icc.mpr ((levelData (n + 1)).intv (prefixFin v (n + 1))).lt.le)).1

private theorem levelData_hi_anti (v : VertexSpace) :
    Antitone (fun n : ℕ ↦ ((levelData n).intv (prefixFin v n)).hi) :=
  antitone_nat_of_succ_le fun n ↦
    (levelData_sub_succ n (prefixFin v (n + 1))
      (right_mem_Icc.mpr ((levelData (n + 1)).intv (prefixFin v (n + 1))).lt.le)).2

/-- Elementary Cantor embedding $\{0, 1\}^{\mathbb{N}} \to [1, 2]$ sending an infinite binary
sequence $v$ to the unique point $\bigcap_{n \ge 0} I_{v|_n}$ in the nested dyadic intervals
avoiding all nontrivial integer linear relations. -/
noncomputable def cantorEmbed (v : VertexSpace) : ℝ :=
  ⨆ n : ℕ, ((levelData n).intv (prefixFin v n)).lo

private theorem cantorEmbed_mem_level (v : VertexSpace) (n : ℕ) :
    cantorEmbed v ∈ ((levelData n).intv (prefixFin v n)).toSet := by
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ((levelData m).intv (prefixFin v m)).lo) := by
    refine ⟨2, ?_⟩; rintro _ ⟨m, rfl⟩
    exact ((levelData m).sub_Icc (prefixFin v m)
      (left_mem_Icc.mpr ((levelData m).intv (prefixFin v m)).lt.le)).2
  refine ⟨le_ciSup hbdd n, ciSup_le fun m ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (levelData_lo_mono v hmn).trans ((levelData n).intv (prefixFin v n)).lt.le
  · exact ((levelData m).intv (prefixFin v m)).lt.le.trans (levelData_hi_anti v hnm)

private theorem cantorEmbed_mem_Icc_aux (v : VertexSpace) : cantorEmbed v ∈ Set.Icc 1 2 :=
  (levelData 0).sub_Icc (prefixFin v 0) (cantorEmbed_mem_level v 0)

theorem cantorEmbed_mem_Icc (v : VertexSpace) : cantorEmbed v ∈ Set.Icc 1 2 :=
  cantorEmbed_mem_Icc_aux v

theorem cantorEmbed_injective : Function.Injective cantorEmbed := by
  intro u v huv; ext k; by_contra hne
  have hpref : prefixFin u (k + 1) ≠ prefixFin v (k + 1) := fun h ↦
    hne (congrFun h ⟨k, Nat.lt_succ_self k⟩)
  refine Set.disjoint_left.mp ((levelData (k + 1)).disj hpref) (cantorEmbed_mem_level u (k + 1)) ?_
  rw [huv]; exact cantorEmbed_mem_level v (k + 1)

theorem continuous_cantorEmbed : Continuous cantorEmbed := by
  rw [continuous_iff_continuousAt]; intro v; dsimp [ContinuousAt]; rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  rw [eventually_nhds_iff]
  refine ⟨{u : VertexSpace | ∀ i : Fin n, u i.1 = v i.1}, fun u hu ↦ ?_, ?_, fun _ ↦ rfl⟩
  · have hmem_u := cantorEmbed_mem_level u n
    rw [show prefixFin u n = prefixFin v n from funext hu] at hmem_u
    have hmem_v := cantorEmbed_mem_level v n
    have hdiam := (levelData n).diam (prefixFin v n)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hmem_u.1, hmem_v.2], by linarith [hmem_u.2, hmem_v.1]⟩
  · have heq : {u : VertexSpace | ∀ i : Fin n, u i.1 = v i.1} =
        ⋂ i : Fin n, (fun u : VertexSpace ↦ u i.1) ⁻¹' {v i.1} := by ext u; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete ({v i.1} : Set Bool)).preimage (continuous_apply i.1)

/-- Rationally independent Cantor subset $L_0 = \mathrm{range}(\mathrm{cantorEmbed}) \subseteq
[1, 2]$. -/
@[expose] noncomputable def rationallyIndependentCantorSet : Set ℝ := Set.range cantorEmbed

/-- Homeomorphism $\{0, 1\}^{\mathbb{N}} \simeq_t L_0$ onto the rationally independent Cantor
set. -/
noncomputable def cantorHomeomorph : VertexSpace ≃ₜ rationallyIndependentCantorSet :=
  (continuous_cantorEmbed.subtype_mk (fun v ↦ ⟨v, rfl⟩)).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective cantorEmbed cantorEmbed_injective)

theorem rationallyIndependentCantorSet_subset_Icc :
    rationallyIndependentCantorSet ⊆ Set.Icc 1 2 := by
  rintro _ ⟨v, rfl⟩; exact cantorEmbed_mem_Icc v

theorem linearIndependent_rationallyIndependentCantorSet :
    LinearIndependent ℚ ((↑) : rationallyIndependentCantorSet → ℝ) := by
  rw [linearIndependent_iff']; intro s g hg; by_contra hnot; push Not at hnot
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnot
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩).ne'
  let e_s : Fin (d + 1) ≃ s := (s.equivFinOfCardEq hd).symm
  let v : Fin (d + 1) → VertexSpace := fun i ↦ (e_s i).1.2.choose
  have hv_spec : ∀ i, cantorEmbed (v i) = ((e_s i).1 : ℝ) := fun i ↦ (e_s i).1.2.choose_spec
  have hv_inj : Function.Injective v := fun i₁ i₂ h ↦
    e_s.injective (Subtype.ext (Subtype.ext (by rw [← hv_spec i₁, ← hv_spec i₂, h])))
  let q_rat : Fin (d + 1) → ℚ := fun i ↦ g (e_s i).1
  let D : ℚ := ∏ i : Fin (d + 1), ((q_rat i).den : ℚ)
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (q_rat i).pos.ne'
  let q_int : Fin (d + 1) → ℤ := fun i ↦
    (q_rat i).num * ∏ j ∈ Finset.univ.erase i, ((q_rat j).den : ℤ)
  have hq_rat_eq : ∀ i, (q_int i : ℚ) = D * q_rat i := by
    intro i; dsimp [q_int, D]
    rw [Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_natCast]
    have hden_ne : ((q_rat i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_rat i).pos.ne'
    apply mul_right_cancel₀ hden_ne
    calc
      ((q_rat i).num : ℚ) * (∏ j ∈ Finset.univ.erase i, ((q_rat j).den : ℚ)) * ((q_rat i).den : ℚ)
        = ((q_rat i).num : ℚ) * (((q_rat i).den : ℚ) *
            ∏ j ∈ Finset.univ.erase i, ((q_rat j).den : ℚ)) := by ring
      _ = ((q_rat i).num : ℚ) * ∏ j : Fin (d + 1), ((q_rat j).den : ℚ) := by
          rw [Finset.mul_prod_erase Finset.univ
            (fun j : Fin (d + 1) ↦ ((q_rat j).den : ℚ)) (Finset.mem_univ i)]
      _ = (∏ j : Fin (d + 1), ((q_rat j).den : ℚ)) * (q_rat i * ((q_rat i).den : ℚ)) := by
          rw [Rat.mul_den_eq_num]; ring
      _ = (∏ j : Fin (d + 1), ((q_rat j).den : ℚ)) * q_rat i * ((q_rat i).den : ℚ) := by ring
  have hq_ne : q_int ≠ 0 := by
    intro hzero; let i₀ : Fin (d + 1) := e_s.symm ⟨x₀, hx₀_mem⟩
    have h0 := congrArg (fun z : Fin (d + 1) → ℤ ↦ (z i₀ : ℚ)) hzero
    rw [Pi.zero_apply, Int.cast_zero, hq_rat_eq i₀] at h0
    have hq0 := (mul_eq_zero.mp h0).resolve_left hD_ne
    exact hx₀_ne (by simpa [q_rat, i₀] using hq0)
  have hsum_zero : ∑ i : Fin (d + 1), (q_int i : ℝ) * cantorEmbed (v i) = 0 := by
    have h1 : ∑ i : Fin (d + 1), (q_int i : ℝ) * cantorEmbed (v i) =
        (D : ℝ) * ∑ i : Fin (d + 1), (q_rat i : ℝ) * ((e_s i).1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Rat.cast_intCast (q_int i), hq_rat_eq i, Rat.cast_mul, hv_spec i]
      ring
    have h2 : ∑ i : Fin (d + 1), (q_rat i : ℝ) * ((e_s i).1 : ℝ) = ∑ x ∈ s, g x • (x : ℝ) := by
      rw [← Finset.sum_coe_sort s (fun x ↦ g x • (x : ℝ))]
      exact Equiv.sum_comp e_s (fun x : s ↦ g x • (x : ℝ))
    rw [h1, h2, hg, mul_zero]
  obtain ⟨j, hj⟩ := exists_enumVec_eq ⟨d, q_int, hq_ne⟩
  let diffCoord : Fin (d + 1) × Fin (d + 1) → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then Nat.find (Function.ne_iff.mp (fun h' ↦ h (hv_inj h'))) + 1 else 0
  let n : ℕ := max j (Finset.univ.sup diffCoord)
  let ι : Fin ((enumVec j).dimPred + 1) → (Fin n → Bool) := fun i ↦
    prefixFin (v (finCongr (by rw [hj]) i)) n
  have hι_inj : Function.Injective ι := by
    intro i₁ i₂ h; refine (finCongr (by rw [hj])).injective ?_
    by_contra hne
    let k := Nat.find (Function.ne_iff.mp (fun h' ↦ hne (hv_inj h')))
    have hk_spec := Nat.find_spec (Function.ne_iff.mp (fun h' ↦ hne (hv_inj h')))
    have hk_lt : k < n := by
      have h1 : k + 1 ≤ diffCoord (finCongr (by rw [hj]) i₁, finCongr (by rw [hj]) i₂) := by
        dsimp only [diffCoord]
        split_ifs with h'
        · exact le_rfl
        · exact absurd hne h'
      exact Nat.lt_of_succ_le (h1.trans ((Finset.le_sup (Finset.mem_univ _)).trans
        (le_max_right _ _)))
    exact hk_spec (congrFun h ⟨k, hk_lt⟩)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := (levelData n).avoid j (le_max_left _ _) ι hι_inj
  have hle := hδ_bound (fun i ↦ cantorEmbed (v (finCongr (by rw [hj]) i)))
    (fun i ↦ cantorEmbed_mem_level _ n)
  rw [sum_vec_eq hj (fun i ↦ cantorEmbed (v i)), hsum_zero, abs_zero] at hle
  linarith

/-! ### Edge Length Assignment -/

/-- Directed-edge length assignment $l : \mathcal{V}^2 \to [1, 2]$ defined by composing coordinate
interleaving with the Cantor embedding into `rationallyIndependentCantorSet`. -/
@[expose] noncomputable def edgeLen (e : VertexSpace × VertexSpace) : ℝ :=
  cantorEmbed (interleave e)

theorem edgeLen_mem_Icc (e : VertexSpace × VertexSpace) : edgeLen e ∈ Set.Icc 1 2 :=
  cantorEmbed_mem_Icc (interleave e)

theorem one_le_edgeLen (e : VertexSpace × VertexSpace) : 1 ≤ edgeLen e :=
  (edgeLen_mem_Icc e).1

theorem edgeLen_le_two (e : VertexSpace × VertexSpace) : edgeLen e ≤ 2 :=
  (edgeLen_mem_Icc e).2

theorem continuous_edgeLen : Continuous edgeLen :=
  continuous_cantorEmbed.comp interleave.continuous

theorem measurable_edgeLen : Measurable edgeLen :=
  continuous_edgeLen.measurable

theorem edgeLen_injective : Function.Injective edgeLen :=
  cantorEmbed_injective.comp interleave.injective

theorem edgeLen_linearIndependent (E : Finset (VertexSpace × VertexSpace)) (q : E → ℚ)
    (hq : ∑ e : E, (q e : ℝ) * edgeLen e.1 = 0) : ∀ e : E, q e = 0 := by
  let f : E → rationallyIndependentCantorSet := fun e ↦ ⟨edgeLen e.1, interleave e.1, rfl⟩
  have hf_inj : Function.Injective f := fun e₁ e₂ h ↦
    Subtype.ext (edgeLen_injective (congrArg Subtype.val h))
  have hli : LinearIndependent ℚ (fun e : E ↦ (f e : ℝ)) :=
    linearIndependent_rationallyIndependentCantorSet.comp f hf_inj
  rw [Fintype.linearIndependent_iff] at hli
  exact hli q (by simpa [f, Rat.smul_def] using hq)

end Papers.arxiv_2608_15344
