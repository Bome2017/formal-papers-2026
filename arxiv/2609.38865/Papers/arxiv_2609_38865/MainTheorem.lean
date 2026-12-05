module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.BlockParameters
import Papers.arxiv_2609_38865.StageSchedule
import Papers.arxiv_2609_38865.StepConstruction

/-!
# Main Theorem: Strongly Minimal Asymptotic Bases with Prescribed Power Growth

This module completes the proof of Theorem 1.1 of Shi-Qiang Chen's preprint `arXiv:2609.38865`
under standard Lean axioms, solving Nathanson's 1988 problem on strongly minimal asymptotic bases
of order `h` with prescribed power-law counting growth `A(x) ≍ x ^ θ`:

1. **Inductive stage tower (`StageApprox`, `StageTransition`)**: starting from `A₀ = {0}`,
   `e₁ = 0`, a rapidly growing initial prime `q₁`, and a sufficiently large initial scale `L₁`,
   applies `lem37` and `extend_prime_isolation` recursively along geometric scales
   `L_s = R ^ (s - 1) * L₁` with dyadic target selection `i(s) = 1 + v₂(s)` to construct an
   increasing chain of finite sets `A_s ⊆ [0, L_s]` and coherent element/prime enumerations
   `(e, q)` stabilized on `[1, #A_s]`.
2. **Global union and asymptotic basis property**: defines `A = ⋃ s, A_s`, proves that the
   overlapping intervals `[λ L_s, μ L_s] ⊆ h • A_s ⊆ h • A` cover every integer `n ≥ λ L₁`, and
   establishes `A.IsAsymptoticAddBasisOfOrder h`.
3. **Two-sided counting-function asymptotics (`A(x) ≍ x ^ θ`)**: combines geometric-series upper
   bounds on `#A_s` with single-stage lower bounds `#(A_s \ A_{s - 1}) ≥ c * L_s ^ θ` to prove
   `(fun x ↦ (countingFun A x : ℝ)) =Θ[Filter.atTop] (fun x ↦ x ^ θ)`.
4. **Essential representation transfer and strong minimality**: shows `A \ A_s ⊆ [δ L_{s + 1}, ∞)`
   with `δ L_{s + 1} > W L_s`, so `P_{e_i}(L_s) ⊆ A.essentialSumset h (e_i)` for every target stage
   `s` with `a_s = e_i`, yielding `E_a(x) ≫_a x ^ ((h - 1) * θ) ≫_a A(x) ^ (h - 1)` for every
   `a ∈ A`.
5. **Nathanson's problem and `PaperLib` bridge**: derives `thm11_nathanson_problem` and
   `thm11_paperLib` directly on `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder` and
   `Set.posRealCount`.

## Main declarations

* `Papers.arxiv_2609_38865.thm11`: Theorem 1.1, producing a strongly minimal
  asymptotic basis `A : Set ℕ` of order `h ≥ 2` with `countingFun A x = Θ(x ^ θ)` for every
  `1 / h < θ ≤ 1 / (h - 1)`.
* `Papers.arxiv_2609_38865.thm11_nathanson_problem`: affirmative solution to Nathanson's 1988
  problem (`A(x) > c * x ^ θ` eventually).
* `Papers.arxiv_2609_38865.thm11_paperLib`: equivalent formulation of Theorem 1.1 on the
  canonical `PaperLib` predicates `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder` and
  `Set.posRealCount`.

## Source correspondence

Corresponds to `Chen20260930.tex`:

* Section 1, Theorem 1.1 (, lines 88–90).
* Section 3, Proof of Theorem 1.1 (lines 4495–5016, equations –).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Pointwise Asymptotics Finset

/-! ### 1. Inductive Stage Construction and Coherence -/

/-- Internal finite stage approximation `(A_s, e_s, q_s)` at stage `s`. -/
private structure StageApprox (h : ℕ) (R q₀ Cstar L₁ : ℝ) (s : ℕ) where
  A : Finset ℕ
  e : ℕ → ℕ
  q : ℕ → ℕ
  hcard : 1 ≤ #A
  hsub_L : ∀ x ∈ A, (x : ℝ) ≤ stageScale R L₁ (s + 1) / R
  hq : PrimeGrowthSeq h q₀ Cstar #A q
  hiso : PairwiseResidueIsolated #A e q A

/-- Internal stage transition bounds between `A_{s - 1}` and `A_s` for `s ≥ 1`. -/
private structure StageTransition (h : ℕ) (θ ρ R σ L₁ c C₁ : ℝ) (s : ℕ)
    (Aprev Acurr : Finset ℕ) (e q : ℕ → ℕ) where
  targetIdx : ℕ
  P_a : Finset ℕ
  htarget_mem : targetIdx ∈ Finset.Icc 1 #Aprev
  hA_sub : Aprev ⊆ Acurr
  hdiff_range : ∀ x ∈ Acurr \ Aprev,
    paramDelta R * stageScale R L₁ s ≤ (x : ℝ) ∧ (x : ℝ) ≤ stageScale R L₁ s
  hdiff_card_lo : c * stageScale R L₁ s ^ θ ≤ (#(Acurr \ Aprev) : ℝ)
  hdiff_card_hi : (#(Acurr \ Aprev) : ℝ) ≤ C₁ * stageScale R L₁ s ^ θ
  hcov : intInterval (paramLambda h R * stageScale R L₁ s) (paramMu h * stageScale R L₁ s) ⊆
    toIntFinset (h • Acurr)
  hPa_W : ∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * stageScale R L₁ s
  hPa_ess : P_a ⊆ h • Acurr \ h • (Acurr.erase (e targetIdx))
  hPa_card : c * ((⌊σ * stageScale R L₁ s ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) /
    (q targetIdx : ℝ)) ≤ (#P_a : ℝ)

private lemma mem_nsmul_set_of_finset {h n : ℕ} {F : Finset ℕ} {A : Set ℕ}
    (hFA : ∀ a ∈ F, a ∈ A) (hn : n ∈ h • F) : n ∈ h • A := by
  have hind : ∀ m : ℕ, ∀ x ∈ m • F, x ∈ m • A := by
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [zero_nsmul, Finset.mem_zero] at hx
      rw [hx, zero_nsmul]
      exact Set.mem_zero.mpr rfl
    | succ m ih =>
      intro x hx
      rw [succ_nsmul, Finset.mem_add] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [succ_nsmul]
      exact Set.add_mem_add (ih y hy) (hFA z hz)
  exact hind h n hn

private lemma not_mem_nsmul_set_of_finset_cut {h n : ℕ} {A_s : Finset ℕ} {A : Set ℕ} {a : ℕ}
    (hcut : ∀ y ∈ A, y ∉ A_s → n < y) (hnot : n ∉ h • (A_s.erase a)) :
    n ∉ h • (A \ {a}) := by
  intro hn
  obtain ⟨x, hxA, hxsum⟩ := (Set.mem_nsmul_iff_exists_fin_sum (A \ {a}) h n).mp hn
  have hx_mem : ∀ j : Fin h, x j ∈ A_s.erase a := by
    intro j
    obtain ⟨hxjA, hxj_ne⟩ := hxA j
    have hxj_le : x j ≤ n :=
      hxsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hxj_As : x j ∈ A_s := by
      by_contra hnotAs
      exact not_lt_of_ge hxj_le (hcut (x j) hxjA hnotAs)
    exact Finset.mem_erase.mpr ⟨hxj_ne, hxj_As⟩
  have hn_in : n ∈ h • (A_s.erase a) := by
    have hsum_mem : ∀ (m : ℕ) (v : Fin m → ℕ),
        (∀ j, v j ∈ A_s.erase a) → ∑ j, v j ∈ m • (A_s.erase a) := by
      intro m
      induction m with
      | zero => intro v _; simp
      | succ m ih =>
        intro v hv
        rw [Fin.sum_univ_castSucc, succ_nsmul]
        exact Finset.add_mem_add (ih (fun j ↦ v j.castSucc) (fun j ↦ hv j.castSucc))
          (hv (Fin.last m))
    exact hxsum ▸ hsum_mem h x hx_mem
  exact hnot hn_in

private lemma countingFun_eq_card_filter {A : Set ℕ} {F : Finset ℕ} {x : ℝ}
    (hFA : ∀ a ∈ F, a ∈ A) (hAF : ∀ a ∈ A, (a : ℝ) ≤ x → a ∈ F) :
    countingFun A x = #(F.filter (fun a : ℕ ↦ (a : ℝ) ≤ x)) := by
  rw [countingFun_def]
  have heq : {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} =
      ((F.filter (fun a : ℕ ↦ (a : ℝ) ≤ x) : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨haA, hax⟩ ↦ ⟨hAF a haA hax, hax⟩, fun ⟨haF, hax⟩ ↦ ⟨hFA a haF, hax⟩⟩
  rw [heq, Set.ncard_coe_finset]

private lemma card_le_countingFun_of_subset {A : Set ℕ} {F : Finset ℕ} {x : ℝ}
    (hFA : ∀ a ∈ F, a ∈ A) (hFx : ∀ a ∈ F, (a : ℝ) ≤ x) :
    #F ≤ countingFun A x := by
  rw [countingFun_def, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun a ha ↦ ?_)
    ((Set.finite_Iic ⌊x⌋₊).subset fun _ hb ↦ Nat.le_floor hb.2)
  have haF : a ∈ F := Finset.mem_coe.mp ha
  exact ⟨hFA a haF, hFx a haF⟩

private lemma stage_transition {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar L₁ c C₁ : ℝ}
    (hh : 2 ≤ h) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hlem37_step : ∀ s : ℕ, 1 ≤ s →
      let L : ℝ := stageScale R L₁ s
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∃ (A₁ P_a : Finset ℕ),
          A₀ ⊆ A₁ ∧
          (∀ x ∈ A₁, (x : ℝ) ≤ L) ∧
          (∀ x ∈ A₁ \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
          (c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
          intInterval (paramLambda h R * L) (paramMu h * L) ⊆ toIntFinset (h • A₁) ∧
          (∀ x ∈ A₁ \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
          (∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * L) ∧
          P_a ⊆ h • A₁ \ h • (A₁.erase (e j)) ∧
          c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ))
    (h2L_step : ∀ s : ℕ, 1 ≤ s →
      2 * stageScale R L₁ s <
        Cstar * η ^ 4 * (⌊σ * stageScale R L₁ s ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ^ 4)
    (hL₁_ge1 : 1 ≤ L₁)
    (s : ℕ) (st : StageApprox h R q₀ Cstar L₁ s)
    (he1_zero : st.e 1 = 0)
    (hQ1_s : (primeProd st.q 1 : ℝ) ≤
      η * (⌊σ * stageScale R L₁ (s + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ))
    (hq1_s : ((st.q 1 ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ (s + 1) ^ ((h : ℝ) * θ - 1)) :
    ∃ (st' : StageApprox h R q₀ Cstar L₁ (s + 1))
      (out : StageTransition h θ ρ R σ L₁ c C₁ (s + 1) st.A st'.A st.e st.q),
      (∀ i ∈ Finset.Icc 1 #st.A, st'.e i = st.e i ∧ st'.q i = st.q i) ∧
      (let T : ℕ := ⌊σ * stageScale R L₁ (s + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
       let k : ℕ := maxProdIndex #st.A st.q (η * (T : ℝ))
       let idx : ℕ := stageTargetIdx (s + 1)
       out.targetIdx =
         if idx ≤ #st.A ∧ idx ≤ k ∧ (st.e idx : ℝ) ≤ ρ * (T : ℝ) / 10 ∧
             ((st.q idx ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ (s + 1) ^ ((h : ℝ) * θ - 1)
         then idx else 1) := by
  classical
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hη_pos : 0 < η := hfb.2.2.2.2.2.2.2.2.1
  have hη_le_halfσ : η ≤ 1 / (2 * σ) :=
    (le_min_iff.mp (le_min_iff.mp hfb.2.2.2.2.2.2.2.2.2.1).1).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR1, hCstar1, _, _⟩ := hbounds.derived_bounds hh
  have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
  let L : ℝ := stageScale R L₁ (s + 1)
  let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
  let k : ℕ := maxProdIndex #st.A st.q (η * (T : ℝ))
  let idx : ℕ := stageTargetIdx (s + 1)
  let j : ℕ :=
    if idx ≤ #st.A ∧ idx ≤ k ∧ (st.e idx : ℝ) ≤ ρ * (T : ℝ) / 10 ∧
        ((st.q idx ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1)
    then idx else 1
  obtain ⟨hk1, _, _, _, _⟩ := maxProdIndex_spec st.hcard hQ1_s
  have hj_Icc : j ∈ Finset.Icc 1 k := by
    dsimp only [j]
    split_ifs with hcond
    · exact Finset.mem_Icc.mpr ⟨one_le_stageTargetIdx (s + 1), hcond.2.1⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩
  have hj_N : j ∈ Finset.Icc 1 #st.A := by
    dsimp only [j]
    split_ifs with hcond
    · exact Finset.mem_Icc.mpr ⟨one_le_stageTargetIdx (s + 1), hcond.1⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, st.hcard⟩
  have hej_le : (st.e j : ℝ) ≤ ρ * (T : ℝ) / 10 := by
    dsimp only [j]
    split_ifs with hcond
    · exact hcond.2.2.1
    · rw [he1_zero, Nat.cast_zero]; positivity
  have hqj_le : ((st.q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) := by
    dsimp only [j]
    split_ifs with hcond
    · exact hcond.2.2.2
    · exact hq1_s
  obtain ⟨A₁, P_a, hA_sub, hA₁_L, hdiff_rng, hdiff_cards, hcov, hav, hPa_W, hPa_ess, hPa_card⟩ :=
    hlem37_step (s + 1) hs1 #st.A j st.e st.q st.A st.hcard st.hsub_L hQ1_s st.hq st.hiso
      hj_Icc hej_le hqj_le
  have hL_ge1 : 1 ≤ L := by
    have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
    have hmono := stageScale_mono hR1.le hL₁_pos.le le_rfl hs1
    rw [stageScale_one] at hmono
    exact hL₁_ge1.trans hmono
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hκ_le1 : ((h - 1 : ℕ) : ℝ) * θ ≤ 1 := by
    have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
    have := mul_le_mul_of_nonneg_left hθ_hi hp_pos.le
    rwa [mul_one_div_cancel hp_pos.ne'] at this
  have hηT_le_L : η * (T : ℝ) ≤ L := by
    have hT_le : (T : ℝ) ≤ σ * L ^ (((h - 1 : ℕ) : ℝ) * θ) :=
      Nat.floor_le (by positivity)
    have hpow_le : L ^ (((h - 1 : ℕ) : ℝ) * θ) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL_ge1 hκ_le1
    have hησ_le : η * σ ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hη_le_halfσ hσ_pos.le
      have hsimpl : 1 / (2 * σ) * σ = 1 / 2 := by field_simp [hσ_pos.ne']
      linarith
    calc
      η * (T : ℝ) ≤ η * (σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)) :=
        mul_le_mul_of_nonneg_left hT_le hη_pos.le
      _ = (η * σ) * L ^ (((h - 1 : ℕ) : ℝ) * θ) := by ring
      _ ≤ 1 * L := mul_le_mul hησ_le hpow_le (by positivity) (by positivity)
      _ = L := one_mul L
  have hA₀_L : ∀ a ∈ st.A, (a : ℝ) ≤ L := fun a ha ↦
    (st.hsub_L a ha).trans (div_le_self hL_pos.le hR1.le)
  have hdiff_L : ∀ x ∈ A₁ \ st.A, (x : ℝ) ≤ L := fun x hx ↦ (hdiff_rng x hx).2
  have hunion_eq : st.A ∪ (A₁ \ st.A) = A₁ := Finset.union_sdiff_of_subset hA_sub
  have hprefix_iso : ∀ i ∈ Finset.Icc 1 #st.A, ∀ y ∈ A₁,
      (y : ℤ) ≡ (st.e i : ℤ) [ZMOD (st.q i : ℤ)] → y = st.e i := by
    intro i hi y hy hmod
    have hy' : y ∈ st.A ∪ (A₁ \ st.A) := hunion_eq.symm ▸ hy
    exact (lem21_union_isolation hh hCstar1 st.hcard st.hq hQ1_s hηT_le_L (h2L_step (s + 1) hs1)
      st.hiso hA₀_L hdiff_L disjoint_sdiff_self_left hav i hi).2 y hy' hmod
  obtain ⟨e', q', hagree, hq', hiso'⟩ := extend_prime_isolation hh hR1 hL_pos.le st.hcard
    st.hq st.hiso hA_sub hA₁_L hprefix_iso
  have hA₁_sub_next : ∀ x ∈ A₁, (x : ℝ) ≤ stageScale R L₁ (s + 2) / R := by
    intro x hx
    have hsucc : stageScale R L₁ (s + 2) = R * L := stageScale_succ hs1
    rw [hsucc, mul_div_cancel_left₀ L (zero_lt_one.trans hR1).ne']
    exact hA₁_L x hx
  have hcard1 : 1 ≤ #A₁ := st.hcard.trans (Finset.card_le_card hA_sub)
  exact ⟨⟨A₁, e', q', hcard1, hA₁_sub_next, hq', hiso'⟩,
    ⟨j, P_a, hj_N, hA_sub, hdiff_rng, hdiff_cards.1, hdiff_cards.2, hcov, hPa_W, hPa_ess,
      hPa_card⟩, hagree, rfl⟩

/-! ### 2. Proof of Theorem 1.1 -/

/-- Existence of a strongly minimal asymptotic basis `A : Set ℕ` of order `h ≥ 2` whose
counting function satisfies `countingFun A x = Θ(x ^ θ)` as `x → ∞`, for any exponent
`1 / h < θ ≤ 1 / (h - 1)`. -/
theorem thm11 {h : ℕ} {θ : ℝ} (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ)
    (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    ∃ A : Set ℕ, IsStronglyMinimalBasis A h ∧
      ((fun x : ℝ ↦ (countingFun A x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) := by
  classical
  -- Step 1: Fix parameters `(b, ρ, R, σ, ζ, η, q₀, Cstar)`, initial prime `q₁`, and scale `L₁`.
  obtain ⟨b, ρ, R, σ, ζ, η, q₀, Cstar, hbounds⟩ := exists_fixedParamBounds hh
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hη_pos : 0 < η := hfb.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, hW_lt_δR, _, _, _, _, _, hR1, hCstar1, _, _⟩ :=
    hbounds.derived_bounds hh
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hθ_pos : 0 < θ := (div_pos one_pos hh_pos).trans hθ_lo
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  let γ : ℝ := (h : ℝ) * θ - 1
  have hκ_pos : 0 < κ := mul_pos hp_pos hθ_pos
  have hγ_pos : 0 < γ := by
    have := (div_lt_iff₀ hh_pos).mp hθ_lo
    dsimp only [γ]; linarith
  obtain ⟨L_step, _, c, hc_pos, C₁, hC₁_pos, hlem37⟩ := lem37 hh hθ_lo hθ_hi hbounds
  obtain ⟨L_21, hL_21⟩ := lem21_threshold hh hθ_lo hCstar1 hσ_pos hη_pos
  obtain ⟨q_init, hq_init, hiso_init⟩ := exists_primeGrowthSeq_one (by omega : 1 ≤ h) q₀ Cstar
  let L_thr : ℝ := max L_step L_21
  obtain ⟨L₁, hL₁_thr, hL₁_stages⟩ :=
    exists_initial_stageScale hh hθ_lo hbounds hq_init (L_star := L_thr)
  have hL₁_ge1 : 1 ≤ L₁ := (le_max_left 1 L_thr).trans hL₁_thr
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
  have hlem37_s : ∀ s : ℕ, 1 ≤ s →
      let L : ℝ := stageScale R L₁ s
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∃ (A₁ P_a : Finset ℕ),
          A₀ ⊆ A₁ ∧ (∀ x ∈ A₁, (x : ℝ) ≤ L) ∧
          (∀ x ∈ A₁ \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
          (c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
          intInterval (paramLambda h R * L) (paramMu h * L) ⊆ toIntFinset (h • A₁) ∧
          (∀ x ∈ A₁ \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
          (∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * L) ∧
          P_a ⊆ h • A₁ \ h • (A₁.erase (e j)) ∧
          c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) := fun s hs ↦
    hlem37 (stageScale R L₁ s) ((le_max_left L_step L_21).trans (hL₁_stages s hs).1)
  have h2L_s : ∀ s : ℕ, 1 ≤ s →
      2 * stageScale R L₁ s <
        Cstar * η ^ 4 * (⌊σ * stageScale R L₁ s ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ^ 4 :=
    fun s hs ↦ hL_21 (stageScale R L₁ s) ((le_max_right L_step L_21).trans (hL₁_stages s hs).1)
  -- Step 2: Build the coherent stage tower `(st_s, out_s)` inductively.
  let st₀ : StageApprox h R q₀ Cstar L₁ 0 :=
    { A := {0}
      e := fun _ ↦ 0
      q := q_init
      hcard := by simp
      hsub_L := fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx, Nat.cast_zero, stageScale_one]
        exact div_nonneg hL₁_pos.le hR_pos.le
      hq := by rw [Finset.card_singleton]; exact hq_init
      hiso := by rw [Finset.card_singleton]; exact hiso_init }
  let Inv : ∀ s : ℕ, StageApprox h R q₀ Cstar L₁ s → Prop :=
    fun _ st ↦ st.e 1 = 0 ∧ st.q 1 = q_init 1
  have hstep_all : ∀ s (st : StageApprox h R q₀ Cstar L₁ s), Inv s st →
      ∃ (st' : StageApprox h R q₀ Cstar L₁ (s + 1))
        (out : StageTransition h θ ρ R σ L₁ c C₁ (s + 1) st.A st'.A st.e st.q),
        Inv (s + 1) st' ∧
        (∀ i ∈ Finset.Icc 1 #st.A, st'.e i = st.e i ∧ st'.q i = st.q i) ∧
        (let T : ℕ := ⌊σ * stageScale R L₁ (s + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
         let k : ℕ := maxProdIndex #st.A st.q (η * (T : ℝ))
         let idx : ℕ := stageTargetIdx (s + 1)
         out.targetIdx =
           if idx ≤ #st.A ∧ idx ≤ k ∧ (st.e idx : ℝ) ≤ ρ * (T : ℝ) / 10 ∧
               ((st.q idx ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ (s + 1) ^ ((h : ℝ) * θ - 1)
           then idx else 1) := by
    intro s st hinv
    have hstage := hL₁_stages (s + 1) (Nat.succ_le_succ (Nat.zero_le s))
    have hQ1_st : (primeProd st.q 1 : ℝ) ≤
        η * (⌊σ * stageScale R L₁ (s + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) := by
      rw [primeProd_one, hinv.2, ← primeProd_one q_init]
      exact hstage.2.2.1
    have hq1_st : ((st.q 1 ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ (s + 1) ^ ((h : ℝ) * θ - 1) := by
      rw [hinv.2]; exact hstage.2.2.2
    obtain ⟨st', out, hagree, htarget⟩ :=
      stage_transition hh hθ_hi hbounds hlem37_s h2L_s hL₁_ge1 s st hinv.1 hQ1_st hq1_st
    have h1_mem : 1 ∈ Finset.Icc 1 #st.A := Finset.mem_Icc.mpr ⟨le_rfl, st.hcard⟩
    have hinv' : Inv (s + 1) st' :=
      ⟨(hagree 1 h1_mem).1.trans hinv.1, (hagree 1 h1_mem).2.trans hinv.2⟩
    exact ⟨st', out, hinv', hagree, htarget⟩
  let tower : (s : ℕ) → {st : StageApprox h R q₀ Cstar L₁ s // Inv s st} :=
    fun s ↦ Nat.rec ⟨st₀, ⟨rfl, rfl⟩⟩
      (fun k prev ↦
        let h := hstep_all k prev.1 prev.2
        ⟨h.choose, h.choose_spec.choose_spec.1⟩) s
  let st : (s : ℕ) → StageApprox h R q₀ Cstar L₁ s := fun s ↦ (tower s).1
  let out : (s : ℕ) → StageTransition h θ ρ R σ L₁ c C₁ (s + 1) (st s).A (st (s + 1)).A (st s).e
      (st s).q :=
    fun s ↦ (hstep_all s (tower s).1 (tower s).2).choose_spec.choose
  have hstep_agree : ∀ s, ∀ i ∈ Finset.Icc 1 #(st s).A,
      (st (s + 1)).e i = (st s).e i ∧ (st (s + 1)).q i = (st s).q i :=
    fun s ↦ (hstep_all s (tower s).1 (tower s).2).choose_spec.choose_spec.2.1
  have hstep_target : ∀ s,
      let T : ℕ := ⌊σ * stageScale R L₁ (s + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      let k : ℕ := maxProdIndex #(st s).A (st s).q (η * (T : ℝ))
      let idx : ℕ := stageTargetIdx (s + 1)
      (out s).targetIdx =
        if idx ≤ #(st s).A ∧ idx ≤ k ∧ ((st s).e idx : ℝ) ≤ ρ * (T : ℝ) / 10 ∧
            (((st s).q idx ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ (s + 1) ^ ((h : ℝ) * θ - 1)
        then idx else 1 :=
    fun s ↦ (hstep_all s (tower s).1 (tower s).2).choose_spec.choose_spec.2.2
  -- Monotonicity of `A_s` and stabilization of `(e_s, q_s)` across stages.
  have hA_mono : ∀ {s t : ℕ}, s ≤ t → (st s).A ⊆ (st t).A := by
    intro s t hst
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => exact Finset.Subset.rfl
    | succ d ih => exact (ih (Nat.le_add_right s d)).trans (out (s + d)).hA_sub
  have heq_stable : ∀ {s t : ℕ}, s ≤ t → ∀ i ∈ Finset.Icc 1 #(st s).A,
      (st t).e i = (st s).e i ∧ (st t).q i = (st s).q i := by
    intro s t hst i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hih := ih (Nat.le_add_right s d)
      have hi_sd : i ∈ Finset.Icc 1 #(st (s + d)).A :=
        Finset.Icc_subset_Icc_right (Finset.card_le_card (hA_mono (Nat.le_add_right s d))) hi
      have h1 := hstep_agree (s + d) i hi_sd
      exact ⟨h1.1.trans hih.1, h1.2.trans hih.2⟩
  -- Step 3: Define `A = ⋃ s, A_s` and prove tail exclusion `A \ A_s ⊆ [δ L_{s + 1}, ∞)`.
  let A : Set ℕ := ⋃ s : ℕ, ((st s).A : Set ℕ)
  have hAs_sub_A : ∀ s a, a ∈ (st s).A → a ∈ A := fun s a ha ↦
    Set.mem_iUnion.mpr ⟨s, ha⟩
  have hA_diff_ge : ∀ s : ℕ, ∀ y ∈ A, y ∉ (st s).A →
      paramDelta R * stageScale R L₁ (s + 1) ≤ (y : ℝ) := by
    intro s y hyA hy_not
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp hyA
    have hst : s < t := by
      by_contra hle
      exact hy_not (hA_mono (not_lt.mp hle) hyt)
    -- Find the first stage `u + 1` where `y` enters `A_{u + 1}`.
    have hex_u : ∃ u : ℕ, s ≤ u ∧ y ∈ (st (u + 1)).A \ (st u).A := by
      have hind : ∀ d : ℕ, y ∈ (st (s + d)).A → y ∉ (st s).A →
          ∃ u : ℕ, s ≤ u ∧ y ∈ (st (u + 1)).A \ (st u).A := by
        intro d
        induction d with
        | zero => intro h1 h2; exact (h2 h1).elim
        | succ d ih =>
          intro hsd hnot
          by_cases hprev : y ∈ (st (s + d)).A
          · exact ih hprev hnot
          · exact ⟨s + d, Nat.le_add_right s d, Finset.mem_sdiff.mpr ⟨hsd, hprev⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst.le
      exact hind d hyt hy_not
    obtain ⟨u, hsu, hyu⟩ := hex_u
    have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
    have hlo_u : paramDelta R * stageScale R L₁ (u + 1) ≤ (y : ℝ) :=
      ((out u).hdiff_range y hyu).1
    have hmono_scale : stageScale R L₁ (s + 1) ≤ stageScale R L₁ (u + 1) :=
      stageScale_mono hR1.le hL₁_pos.le (Nat.succ_le_succ (Nat.zero_le s)) (Nat.succ_le_succ hsu)
    exact (mul_le_mul_of_nonneg_left hmono_scale hδ_pos.le).trans hlo_u
  -- Step 4: Prove that `A` is an asymptotic additive basis of order `h`.
  have hbasis : A.IsAsymptoticAddBasisOfOrder h := by
    rw [Set.isAsymptoticAddBasisOfOrder_iff_eventually]
    refine Filter.eventually_atTop.mpr ⟨⌈paramLambda h R * L₁⌉₊, fun n hn ↦ ?_⟩
    have hnR : paramLambda h R * L₁ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    obtain ⟨s, hs1, hns⟩ := stageScale_windows_cover hh hbounds hL₁_ge1 hnR
    have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs1
    have hcov_s := (out (s - 1)).hcov
    rw [hs_eq] at hcov_s
    have hnz : (n : ℤ) ∈ toIntFinset (h • (st s).A) := hcov_s hns
    obtain ⟨m, hm, hmn⟩ := mem_toIntFinset.mp hnz
    have hmn_eq : m = n := Nat.cast_injective hmn
    exact mem_nsmul_set_of_finset (hAs_sub_A s) (hmn_eq ▸ hm)
  -- Step 5: Telescoping cardinality `#A_s = 1 + ∑_{t=1}^s #(A_t \ A_{t-1})` and `A(x) ≍ x ^ θ`.
  have hcard_telescope : ∀ s : ℕ,
      #(st s).A = 1 + ∑ t ∈ Finset.Icc 1 s, #((st t).A \ (st (t - 1)).A) := by
    intro s
    induction s with
    | zero =>
      have hA0 : (st 0).A = {0} := rfl
      simp [hA0]
    | succ s ih =>
      have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      have hcard_add : #(st (s + 1)).A = #(st s).A + #((st (s + 1)).A \ (st s).A) := by
        have h := Finset.card_sdiff_add_card_eq_card (out s).hA_sub
        omega
      omega
  have hcard_upper : ∀ s : ℕ, 1 ≤ s →
      (#(st s).A : ℝ) ≤ 1 + (C₁ / (1 - R ^ (-θ))) * stageScale R L₁ s ^ θ := by
    intro s hs1
    have hsum_le : ∑ t ∈ Finset.Icc 1 s, (#((st t).A \ (st (t - 1)).A) : ℝ) ≤
        C₁ * ∑ t ∈ Finset.Icc 1 s, stageScale R L₁ t ^ θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hhi := (out (t - 1)).hdiff_card_hi
      rwa [Nat.sub_add_cancel ht1] at hhi
    have hgeom := stageScale_rpow_sum_le hR1 hL₁_pos hθ_pos hs1
    have hteleR : (#(st s).A : ℝ) =
        1 + ∑ t ∈ Finset.Icc 1 s, (#((st t).A \ (st (t - 1)).A) : ℝ) := by
      exact_mod_cast hcard_telescope s
    rw [hteleR]
    have hmul := mul_le_mul_of_nonneg_left hgeom hC₁_pos.le
    calc
      1 + ∑ t ∈ Finset.Icc 1 s, (#((st t).A \ (st (t - 1)).A) : ℝ)
          ≤ 1 + C₁ * ∑ t ∈ Finset.Icc 1 s, stageScale R L₁ t ^ θ := by linarith
      _ ≤ 1 + C₁ * (stageScale R L₁ s ^ θ / (1 - R ^ (-θ))) := by linarith
      _ = 1 + (C₁ / (1 - R ^ (-θ))) * stageScale R L₁ s ^ θ := by ring
  have hcard_lower : ∀ s : ℕ, 1 ≤ s → c * stageScale R L₁ s ^ θ ≤ (#(st s).A : ℝ) := by
    intro s hs1
    have hsub : (st s).A \ (st (s - 1)).A ⊆ (st s).A := Finset.sdiff_subset
    have hlo := (out (s - 1)).hdiff_card_lo
    rw [Nat.sub_add_cancel hs1] at hlo
    exact hlo.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
  have hr_lt1 : R ^ (-θ) < 1 := by
    rw [Real.rpow_neg hR_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hR1 hθ_pos)
  have hden_pos : 0 < 1 - R ^ (-θ) := sub_pos.mpr hr_lt1
  let C_up : ℝ := (C₁ / (1 - R ^ (-θ))) * (paramDelta R) ^ (-θ) + 1
  let c_lo : ℝ := c * R ^ (-θ)
  have hC_up_pos : 0 < C_up := by positivity
  have hc_lo_pos : 0 < c_lo := by positivity
  have hcounting_theta :
      ((fun x : ℝ ↦ (countingFun A x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) := by
    rw [countingFun_isTheta_iff_eventually_bounds hθ_pos]
    refine ⟨c_lo, hc_lo_pos, C_up, hC_up_pos, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max (max 1 L₁) (paramDelta R * L₁))] with x hx
    have hx1 : 1 ≤ x := ((le_max_left 1 L₁).trans (le_max_left _ _)).trans hx
    have hxL₁ : L₁ ≤ x := ((le_max_right 1 L₁).trans (le_max_left _ _)).trans hx
    have hxδL₁ : paramDelta R * L₁ ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    constructor
    · -- Lower bound: choose `s ≥ 1` with `L_s ≤ x < L_{s + 1} = R L_s`.
      obtain ⟨s, hs1, hLs_le, hx_lt⟩ :=
        exists_stageScale_bracket (1 : ℝ) x hR1 hL₁_pos one_pos (by simpa using hxL₁)
      rw [one_mul] at hLs_le hx_lt
      rw [stageScale_succ hs1] at hx_lt
      have hdiff_le_x : ∀ a ∈ (st s).A \ (st (s - 1)).A, (a : ℝ) ≤ x := fun a ha ↦ by
        have hhi := ((out (s - 1)).hdiff_range a (by rwa [Nat.sub_add_cancel hs1])).2
        rw [Nat.sub_add_cancel hs1] at hhi
        exact hhi.trans hLs_le
      have hdiff_sub_A : ∀ a ∈ (st s).A \ (st (s - 1)).A, a ∈ A := fun a ha ↦
        hAs_sub_A s a (Finset.sdiff_subset ha)
      have hcnt_ge : (#((st s).A \ (st (s - 1)).A) : ℝ) ≤ (countingFun A x : ℝ) := by
        exact_mod_cast card_le_countingFun_of_subset hdiff_sub_A hdiff_le_x
      have hlo_s := (out (s - 1)).hdiff_card_lo
      rw [Nat.sub_add_cancel hs1] at hlo_s
      have hLs_gt : R⁻¹ * x < stageScale R L₁ s := by
        rw [inv_mul_lt_iff₀ hR_pos]; exact hx_lt
      have hpow_gt : R ^ (-θ) * x ^ θ ≤ stageScale R L₁ s ^ θ := by
        have h1 := Real.rpow_le_rpow (by positivity) hLs_gt.le hθ_pos.le
        rwa [Real.mul_rpow (by positivity) hx_pos.le, Real.inv_rpow hR_pos.le,
          ← Real.rpow_neg hR_pos.le] at h1
      calc
        c_lo * x ^ θ = c * (R ^ (-θ) * x ^ θ) := by dsimp only [c_lo]; ring
        _ ≤ c * stageScale R L₁ s ^ θ := mul_le_mul_of_nonneg_left hpow_gt hc_pos.le
        _ ≤ (#((st s).A \ (st (s - 1)).A) : ℝ) := hlo_s
        _ ≤ (countingFun A x : ℝ) := hcnt_ge
    · -- Upper bound: choose `s ≥ 1` with `δ L_s ≤ x < δ L_{s + 1}`.
      obtain ⟨s, hs1, hδLs_le, hx_lt⟩ :=
        exists_stageScale_bracket (paramDelta R) x hR1 hL₁_pos hδ_pos hxδL₁
      have hA_in_As : ∀ a ∈ A, (a : ℝ) ≤ x → a ∈ (st s).A := by
        intro a haA hax
        by_contra hnot
        have hge := hA_diff_ge s a haA hnot
        linarith
      have hcnt_le : (countingFun A x : ℝ) ≤ (#(st s).A : ℝ) := by
        rw [countingFun_eq_card_filter (hAs_sub_A s) hA_in_As]
        exact_mod_cast Finset.card_filter_le (st s).A (fun a : ℕ ↦ (a : ℝ) ≤ x)
      have hLs_le_x : stageScale R L₁ s ≤ (paramDelta R)⁻¹ * x := by
        rw [le_inv_mul_iff₀ hδ_pos]; exact hδLs_le
      have hLs_pos : 0 < stageScale R L₁ s := stageScale_pos hR_pos hL₁_pos s
      have hpow_le : stageScale R L₁ s ^ θ ≤ (paramDelta R) ^ (-θ) * x ^ θ := by
        have h1 := Real.rpow_le_rpow hLs_pos.le hLs_le_x hθ_pos.le
        rwa [Real.mul_rpow (by positivity) hx_pos.le, Real.inv_rpow hδ_pos.le,
          ← Real.rpow_neg hδ_pos.le] at h1
      have h1_le_xpow : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθ_pos.le
      calc
        (countingFun A x : ℝ) ≤ (#(st s).A : ℝ) := hcnt_le
        _ ≤ 1 + (C₁ / (1 - R ^ (-θ))) * stageScale R L₁ s ^ θ := hcard_upper s hs1
        _ ≤ x ^ θ + (C₁ / (1 - R ^ (-θ))) * ((paramDelta R) ^ (-θ) * x ^ θ) := by
          have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ C₁ / (1 - R ^ (-θ)))
          linarith
        _ = C_up * x ^ θ := by dsimp only [C_up]; ring
  -- Step 6: Prove strong minimality `E_a(x) ≫_a A(x) ^ (h - 1)` for every `a ∈ A`.
  have hstrong : ∀ a ∈ A, ∃ c_a > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c_a * (countingFun A x : ℝ) ^ (h - 1) ≤ (countingFun (A.essentialSumset h a) x : ℝ) := by
    intro a haA
    -- Locate the enumeration index `i ≥ 1` of `a` at the first stage `s₀` containing `a`.
    obtain ⟨s₀, ha_s₀⟩ := Set.mem_iUnion.mp haA
    have hA_eq_img := (pairwiseResidueIsolated_iff.mp (st s₀).hiso).1
    have ha_s₀' : a ∈ (st s₀).A := Finset.mem_coe.mp ha_s₀
    rw [hA_eq_img, Finset.mem_image] at ha_s₀'
    obtain ⟨i, hi_Icc, hei_eq⟩ := ha_s₀'
    obtain ⟨hi1, hi_card₀⟩ := Finset.mem_Icc.mp hi_Icc
    let q_i : ℕ := (st s₀).q i
    let Q_i : ℕ := primeProd (st s₀).q i
    have hqi_pos : (0 : ℝ) < (q_i : ℝ) := by
      exact_mod_cast ((primeGrowthSeq_iff.mp (st s₀).hq).1 i hi_Icc).pos
    have hstab_i : ∀ s : ℕ, s₀ ≤ s →
        i ≤ #(st s).A ∧ (st s).e i = a ∧ (st s).q i = q_i ∧ primeProd (st s).q i = Q_i := by
      intro s hs
      have hcard_le : #(st s₀).A ≤ #(st s).A := Finset.card_le_card (hA_mono hs)
      have hst_eq := heq_stable hs i hi_Icc
      have hprod_eq : primeProd (st s).q i = Q_i := by
        dsimp only [Q_i]
        rw [primeProd_def, primeProd_def]
        refine Finset.prod_congr rfl fun ν hν ↦ ?_
        exact (heq_stable hs ν (Finset.Icc_subset_Icc_right hi_card₀ hν)).2
      exact ⟨hi_card₀.trans hcard_le, hst_eq.1.trans hei_eq, hst_eq.2, hprod_eq⟩
    -- Choose `S_i ≥ s₀ + 1` so that for all `s ≥ S_i`, index `i` is admissible at stage `s`.
    have htend_Ls : Filter.Tendsto (stageScale R L₁) Filter.atTop Filter.atTop :=
      tendsto_stageScale_atTop hR1 hL₁_pos
    have htend_σLκ : Filter.Tendsto (fun s : ℕ ↦ σ * stageScale R L₁ s ^ κ)
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hκ_pos).comp htend_Ls).const_mul_atTop hσ_pos
    have htend_Lγ : Filter.Tendsto (fun s : ℕ ↦ stageScale R L₁ s ^ γ)
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hγ_pos).comp htend_Ls
    have hev_S : ∀ᶠ s : ℕ in Filter.atTop,
        s₀ + 1 ≤ s ∧
        2 ≤ σ * stageScale R L₁ s ^ κ ∧
        (Q_i : ℝ) / η + 1 ≤ σ * stageScale R L₁ s ^ κ ∧
        10 * (a : ℝ) / ρ + 1 ≤ σ * stageScale R L₁ s ^ κ ∧
        ((q_i ^ (h - 1) : ℕ) : ℝ) ≤ stageScale R L₁ s ^ γ := by
      filter_upwards [Filter.eventually_ge_atTop (s₀ + 1),
        htend_σLκ.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
        htend_σLκ.eventually (Filter.eventually_ge_atTop ((Q_i : ℝ) / η + 1)),
        htend_σLκ.eventually (Filter.eventually_ge_atTop (10 * (a : ℝ) / ρ + 1)),
        htend_Lγ.eventually (Filter.eventually_ge_atTop ((q_i ^ (h - 1) : ℕ) : ℝ))]
        with s h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨S_i, hS_i⟩ := Filter.eventually_atTop.mp hev_S
    have hS_ge1 : 1 ≤ S_i := by
      have := (hS_i S_i le_rfl).1; omega
    have hW_pos : 0 < paramW ρ := by
      rw [paramW_def, blockOmega_def, paramEps_def]; linarith
    -- For every target stage `s ≥ S_i` with `stageTargetIdx s = i`, `P_a ⊆ E_a ∩ [0, W L_s]`.
    have htarget_ess : ∀ s : ℕ, S_i ≤ s → stageTargetIdx s = i →
        let L_s : ℝ := stageScale R L₁ s
        let T_s : ℕ := ⌊σ * L_s ^ κ⌋₊
        ∃ P : Finset ℕ,
          (∀ n ∈ P, (n : ℝ) ≤ paramW ρ * L_s) ∧
          (∀ n ∈ P, n ∈ A.essentialSumset h a) ∧
          (c * σ / (2 * (q_i : ℝ))) * L_s ^ κ ≤ (#P : ℝ) := by
      intro s hsS hs_idx L_s T_s
      obtain ⟨hs_s0, h2_le, hQ_le, ha_le, hq_le⟩ := hS_i s hsS
      have hs1 : 1 ≤ s := by omega
      have hpred_ge : s₀ ≤ s - 1 := by omega
      have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs1
      obtain ⟨hi_card, he_eq, hq_eq, hQ_eq⟩ := hstab_i (s - 1) hpred_ge
      have hT_lb : (σ / 2) * L_s ^ κ ≤ (T_s : ℝ) := by
        have hlt := Nat.lt_floor_add_one (σ * L_s ^ κ)
        dsimp only [T_s, L_s]; linarith
      have hQ_adm : (primeProd (st (s - 1)).q i : ℝ) ≤ η * (T_s : ℝ) := by
        rw [hQ_eq]
        have hlt : (Q_i : ℝ) / η < (T_s : ℝ) := by
          have := Nat.lt_floor_add_one (σ * L_s ^ κ)
          dsimp only [T_s, L_s]; linarith
        linarith [(div_lt_iff₀ hη_pos).mp hlt]
      have ha_adm : ((st (s - 1)).e i : ℝ) ≤ ρ * (T_s : ℝ) / 10 := by
        rw [he_eq]
        have hlt : 10 * (a : ℝ) / ρ < (T_s : ℝ) := by
          have := Nat.lt_floor_add_one (σ * L_s ^ κ)
          dsimp only [T_s, L_s]; linarith
        linarith [(div_lt_iff₀ hρ_pos).mp hlt]
      have hq_adm : (((st (s - 1)).q i ^ (h - 1) : ℕ) : ℝ) ≤ L_s ^ γ := by
        rw [hq_eq]; exact hq_le
      have hQ1_adm : (primeProd (st (s - 1)).q 1 : ℝ) ≤ η * (T_s : ℝ) := by
        have h1 : (st (s - 1)).q 1 = q_init 1 := (tower (s - 1)).2.2
        rw [primeProd_one, h1, ← primeProd_one q_init]
        exact (hL₁_stages s hs1).2.2.1
      have hi_le_k : i ≤ maxProdIndex #(st (s - 1)).A (st (s - 1)).q (η * (T_s : ℝ)) := by
        have hspec := maxProdIndex_spec (st (s - 1)).hcard hQ1_adm
        exact hspec.2.2.2.1 i (Finset.mem_Icc.mpr ⟨hi1, hi_card⟩) hQ_adm
      have htarget_eq : (out (s - 1)).targetIdx = i := by
        have ht := hstep_target (s - 1)
        simp only [hs_eq] at ht
        rw [ht, hs_idx]
        exact ite_eq_left_iff.mpr fun hnot ↦
          (hnot ⟨hi_card, hi_le_k, ha_adm, hq_adm⟩).elim
      let P : Finset ℕ := (out (s - 1)).P_a
      have hP_W : ∀ n ∈ P, (n : ℝ) ≤ paramW ρ * L_s := by
        intro n hn
        have := (out (s - 1)).hPa_W n hn
        rwa [hs_eq] at this
      have hst_eq_A : (st (s - 1 + 1)).A = (st s).A := by rw [hs_eq]
      have hP_ess_s : P ⊆ h • (st s).A \ h • ((st s).A.erase a) := by
        have h1 : P ⊆ h • (st (s - 1 + 1)).A \
            h • ((st (s - 1 + 1)).A.erase ((st (s - 1)).e (out (s - 1)).targetIdx)) :=
          (out (s - 1)).hPa_ess
        rwa [htarget_eq, he_eq, hst_eq_A] at h1
      have hP_ess_A : ∀ n ∈ P, n ∈ A.essentialSumset h a := by
        intro n hn
        obtain ⟨hn_in, hn_not⟩ := Finset.mem_sdiff.mp (hP_ess_s hn)
        rw [Set.mem_essentialSumset_iff]
        refine ⟨mem_nsmul_set_of_finset (hAs_sub_A s) hn_in,
          not_mem_nsmul_set_of_finset_cut (fun y hyA hy_not ↦ ?_) hn_not⟩
        have hy_ge := hA_diff_ge s y hyA hy_not
        have hLs_pos : 0 < L_s := stageScale_pos hR_pos hL₁_pos s
        have hW_lt : paramW ρ * L_s < paramDelta R * stageScale R L₁ (s + 1) := by
          rw [stageScale_succ hs1, ← mul_assoc]
          exact mul_lt_mul_of_pos_right hW_lt_δR hLs_pos
        have hn_lt_y : (n : ℝ) < (y : ℝ) := (hP_W n hn).trans_lt (hW_lt.trans_le hy_ge)
        exact_mod_cast hn_lt_y
      have hP_card_T : c * ((T_s : ℝ) / (q_i : ℝ)) ≤ (#P : ℝ) := by
        have h1 : c * ((⌊σ * stageScale R L₁ (s - 1 + 1) ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) /
            ((st (s - 1)).q (out (s - 1)).targetIdx : ℝ)) ≤ (#P : ℝ) := (out (s - 1)).hPa_card
        rwa [htarget_eq, hq_eq, hs_eq] at h1
      have hP_card_L : (c * σ / (2 * (q_i : ℝ))) * L_s ^ κ ≤ (#P : ℝ) := by
        have h1 : (c * σ / (2 * (q_i : ℝ))) * L_s ^ κ =
            c * (((σ / 2) * L_s ^ κ) / (q_i : ℝ)) := by ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hT_lb hqi_pos.le) hc_pos.le).trans hP_card_T
      exact ⟨P, hP_W, hP_ess_A, hP_card_L⟩
    -- Combine scale bracketing along target stages with `A(x) ≤ C_up * x ^ θ`.
    let G_i : ℕ := 2 ^ i
    let c_E : ℝ := c * σ / (2 * (q_i : ℝ) * (paramW ρ * R ^ G_i) ^ κ)
    have hc_E_pos : 0 < c_E := by positivity
    obtain ⟨_, _, C_a, hCa_pos, hCa_ev⟩ :=
      (countingFun_isTheta_iff_eventually_bounds hθ_pos).mp hcounting_theta
    let c_a : ℝ := c_E / C_a ^ (h - 1)
    have hc_a_pos : 0 < c_a := by positivity
    refine ⟨c_a, hc_a_pos, ?_⟩
    filter_upwards [hCa_ev,
      Filter.eventually_ge_atTop (max 1 (paramW ρ * stageScale R L₁ S_i * R ^ G_i))]
      with x hxA hx_big
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx_big
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx_br : paramW ρ * stageScale R L₁ S_i * R ^ (2 ^ i) ≤ x :=
      (le_max_right _ _).trans hx_big
    obtain ⟨s, hsS, hs_idx, hWLs_le, hLs_gt⟩ :=
      exists_stageTargetIdx_scale_bracket (paramW ρ) x hi1 hS_ge1 hW_pos hL₁_pos hR1 hx_br
    obtain ⟨P, hP_W, hP_ess, hP_card⟩ := htarget_ess s hsS hs_idx
    have hE_ge_P : (#P : ℝ) ≤ (countingFun (A.essentialSumset h a) x : ℝ) := by
      exact_mod_cast card_le_countingFun_of_subset hP_ess (fun n hn ↦ (hP_W n hn).trans hWLs_le)
    have hden_pos' : 0 < paramW ρ * R ^ G_i := by positivity
    have hpow_ge : x ^ κ / (paramW ρ * R ^ G_i) ^ κ ≤ stageScale R L₁ s ^ κ := by
      have h1 := Real.rpow_le_rpow (by positivity) hLs_gt.le hκ_pos.le
      rwa [Real.div_rpow hx_pos.le hden_pos'.le] at h1
    have hE_ge_xκ : c_E * x ^ κ ≤ (countingFun (A.essentialSumset h a) x : ℝ) := by
      calc
        c_E * x ^ κ = (c * σ / (2 * (q_i : ℝ))) * (x ^ κ / (paramW ρ * R ^ G_i) ^ κ) := by
          dsimp only [c_E]; ring
        _ ≤ (c * σ / (2 * (q_i : ℝ))) * stageScale R L₁ s ^ κ :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        _ ≤ (#P : ℝ) := hP_card
        _ ≤ (countingFun (A.essentialSumset h a) x : ℝ) := hE_ge_P
    have hAx_pow : (countingFun A x : ℝ) ^ (h - 1) ≤ C_a ^ (h - 1) * x ^ κ := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hxA.2 (h - 1)
      rw [mul_pow, ← Real.rpow_natCast (x ^ θ) (h - 1), ← Real.rpow_mul hx_pos.le,
        mul_comm θ] at h1
      exact h1
    calc
      c_a * (countingFun A x : ℝ) ^ (h - 1)
          ≤ c_a * (C_a ^ (h - 1) * x ^ κ) := mul_le_mul_of_nonneg_left hAx_pow hc_a_pos.le
      _ = c_E * x ^ κ := by
        dsimp only [c_a]; field_simp [(pow_pos hCa_pos (h - 1)).ne']
      _ ≤ (countingFun (A.essentialSumset h a) x : ℝ) := hE_ge_xκ
  exact ⟨A, isStronglyMinimalBasis_iff.mpr ⟨hbasis, hstrong⟩, hcounting_theta⟩

/-- Existence of a strongly minimal asymptotic basis `A : Set ℕ` of order `h ≥ 2` and a constant
`c > 0` such that `c * x ^ θ < countingFun A x` for all sufficiently large `x`, whenever
`1 / h < θ ≤ 1 / (h - 1)`. -/
theorem thm11_nathanson_problem {h : ℕ} {θ : ℝ} (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ)
    (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    ∃ (A : Set ℕ), IsStronglyMinimalBasis A h ∧
      ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop, c * x ^ θ < (countingFun A x : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hθ_pos : 0 < θ := (div_pos one_pos hh_pos).trans hθ_lo
  obtain ⟨A, hsm, htheta⟩ := thm11 hh hθ_lo hθ_hi
  obtain ⟨c₁, hc₁, _, _, hev⟩ := (countingFun_isTheta_iff_eventually_bounds hθ_pos).mp htheta
  refine ⟨A, hsm, c₁ / 2, half_pos hc₁, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx1) θ
  linarith [hx.1, mul_pos (half_pos hc₁) hxpow]

/-- Existence of a strongly minimal asymptotic additive basis `A : Set ℕ` of order `h ≥ 2`
(in the sense of `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`) satisfying
`A.posRealCount x = Θ(x ^ θ)` as `x → ∞`, for any exponent `1 / h < θ ≤ 1 / (h - 1)`. -/
theorem thm11_paperLib {h : ℕ} {θ : ℝ} (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ)
    (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    ∃ A : Set ℕ, A.IsStronglyMinimalAsymptoticAddBasisOfOrder h ∧
      ((fun x : ℝ ↦ (A.posRealCount x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hθ_pos : 0 < θ := (div_pos one_pos hh_pos).trans hθ_lo
  obtain ⟨A, hsm, htheta⟩ := thm11 hh hθ_lo hθ_hi
  exact ⟨A, (isStronglyMinimalBasis_iff_isStronglyMinimalAsymptoticAddBasisOfOrder hh).mp hsm,
    (countingFun_isTheta_iff_posRealCount_isTheta hθ_pos).mp htheta⟩

end Papers.arxiv_2609_38865
