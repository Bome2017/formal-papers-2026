module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Weight Sequence Basics for `arXiv:2610.11902` (Section 2.1–2.2)

Develops the core weight-sequence properties from Section 2.1–2.2 of Gerhard Schindl, *The
differentiation and integration operator on weighted spaces of analytic functions in the weight
sequence setting* (`arXiv:2610.11902`): monotonicity of roots, strong logarithmic convexity
(`\eqref{stronglc}`), moderate growth characterizations (`\eqref{quotientrootcompprop}`,
`\eqref{quotientrootcomppropgen}`), growth relations (`\preceq`, `\approx`, `\vartriangleleft`),
rescaling, Gevrey sequences, and Stirling bounds and asymptotics (`\eqref{stirling}`).

## Source correspondence

* `\label{defweightsequ}`, `\eqref{quotientrootcompprop}`, `\eqref{quotientrootcomppropgen}`
* `\eqref{stronglc}`, `\eqref{stirling}`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset Set Topology

/-! ### Section 1: Auxiliary Root, Power, and Product Lemmas -/

lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    (x ^ p) ^ ((p : ℝ)⁻¹) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

lemma rpow_nat_inv_pow {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    (x ^ ((p : ℝ)⁻¹)) ^ p = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h1

private lemma prod_Ioc_le_pow {M : ℕ → ℝ} (hM : IsLogConvexSeq M) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : ∏ i ∈ Finset.Ioc a b, quotSeq M i ≤ (quotSeq M b) ^ (b - a) :=
  (Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦
    hM.monotoneOn_quotSeq (le_trans ha (Finset.mem_Ioc.mp hi).1.le) (le_trans ha hab)
      (Finset.mem_Ioc.mp hi).2).trans_eq (by simp [Nat.card_Ioc])

private lemma pow_le_prod_Ioc {M : ℕ → ℝ} (hM : IsLogConvexSeq M) {a b : ℕ} (ha : 1 ≤ a) :
    (quotSeq M a) ^ (b - a) ≤ ∏ i ∈ Finset.Ioc a b, quotSeq M i :=
  (by simp [Nat.card_Ioc] : (quotSeq M a) ^ (b - a) = ∏ _i ∈ Finset.Ioc a b, quotSeq M a) ▸
    Finset.prod_le_prod₀ (fun _ _ ↦ (hM.quotSeq_pos a).le) fun i hi ↦
      hM.monotoneOn_quotSeq ha (le_trans ha (Finset.mem_Ioc.mp hi).1.le)
        (Finset.mem_Ioc.mp hi).1.le

/-- For a normalized log-convex sequence, $M_p^{1/p} \le \mu_{p+1}$ for $p \ge 1$. -/
theorem root_le_quotSeq_succ {M : ℕ → ℝ} (hM : IsLogConvexSeq M) (h0 : M 0 = 1)
    {p : ℕ} (hp : 1 ≤ p) : (M p) ^ ((p : ℝ)⁻¹) ≤ quotSeq M (p + 1) :=
  (hM.root_le_quotSeq h0 hp).trans
    (hM.monotoneOn_quotSeq hp (Nat.le_trans hp (Nat.le_succ p)) (Nat.le_succ p))

/-- For a normalized log-convex sequence, $M_p^{1/p} \le M_q^{1/q}$ whenever $1 \le p \le q$. -/
theorem root_mono {M : ℕ → ℝ} (hM : IsLogConvexSeq M) (h0 : M 0 = 1) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) : (M p) ^ ((p : ℝ)⁻¹) ≤ (M q) ^ ((q : ℝ)⁻¹) := by
  have hMp : 0 ≤ M p := (hM.pos p).le
  have h1 : M p ≤ (quotSeq M p) ^ p := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg hMp _) (hM.root_le_quotSeq h0 hp) p
    rwa [rpow_nat_inv_pow hMp hp] at this
  have h2 : (quotSeq M p) ^ (q - p) ≤ M q / M p := by
    rw [le_div_iff₀ (hM.pos p), mul_comm, ← mul_prod_Ioc_quotSeq hM.ne_zero hpq]
    exact mul_le_mul_of_nonneg_left (pow_le_prod_Ioc hM hp) hMp
  have hpow : M p ^ q ≤ M q ^ p := by
    have hmul : M p ^ (q - p) ≤ (M q / M p) ^ p :=
      (pow_le_pow_left₀ hMp h1 (q - p)).trans
        ((by rw [← pow_mul, ← pow_mul, mul_comm] :
          ((quotSeq M p) ^ p) ^ (q - p) = ((quotSeq M p) ^ (q - p)) ^ p) ▸
          pow_le_pow_left₀ (pow_nonneg (hM.quotSeq_pos p).le _) h2 p)
    rw [div_pow, le_div_iff₀ (pow_pos (hM.pos p) p)] at hmul
    rwa [← pow_add, Nat.sub_add_cancel hpq] at hmul
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hr := Real.rpow_le_rpow (pow_nonneg hMp q) hpow (by positivity : (0 : ℝ) ≤ ((p : ℝ) * q)⁻¹)
  have hL : ((M p ^ q) : ℝ) ^ (((p : ℝ) * q)⁻¹) = (M p) ^ ((p : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMp]; congr 1; field_simp
  have hR : ((M q ^ p) : ℝ) ^ (((p : ℝ) * q)⁻¹) = (M q) ^ ((q : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM.pos q).le]; congr 1; field_simp
  rwa [hL, hR] at hr

/-- Monotonicity of $p \mapsto M_p^{1/p}$ on `Set.Ici 1` for a normalized log-convex sequence. -/
theorem monotoneOn_root {M : ℕ → ℝ} (hM : IsLogConvexSeq M) (h0 : M 0 = 1) :
    MonotoneOn (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) (Set.Ici 1) :=
  fun _ ha _ _ hab ↦ root_mono hM h0 ha hab

private lemma root_ge_of_quotSeq_ge {M : ℕ → ℝ} (hM : IsLogConvexSeq M) {c : ℝ} (hc : 0 < c)
    {N : ℕ} (hN : ∀ k ≥ N, c ≤ quotSeq M k) {p : ℕ} (hp : N ≤ p) (hp1 : 1 ≤ p) :
    (M N / c ^ N) ^ ((p : ℝ)⁻¹) * c ≤ (M p) ^ ((p : ℝ)⁻¹) := by
  have hprod : c ^ (p - N) ≤ ∏ i ∈ Finset.Ioc N p, quotSeq M i :=
    (by simp [Nat.card_Ioc] : c ^ (p - N) = ∏ _i ∈ Finset.Ioc N p, c) ▸
      Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) fun i hi ↦ hN i (Finset.mem_Ioc.mp hi).1.le
  have hMp : M N / c ^ N * c ^ p ≤ M p := by
    rw [show c ^ p = c ^ N * c ^ (p - N) by rw [← pow_add, Nat.add_sub_of_le hp],
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero N hc.ne'), ← mul_prod_Ioc_quotSeq hM.ne_zero hp]
    exact mul_le_mul_of_nonneg_left hprod (hM.pos N).le
  have hMNN : 0 ≤ M N / c ^ N := div_nonneg (hM.pos N).le (pow_nonneg hc.le N)
  have h1 := Real.rpow_le_rpow (mul_nonneg hMNN (pow_nonneg hc.le p)) hMp
    (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
  rwa [Real.mul_rpow hMNN (pow_nonneg hc.le p), rpow_inv_nat_pow hc.le hp1] at h1

/-- A normalized log-convex sequence with `quotSeq M → +∞` is a log-convex weight sequence. -/
theorem isLogConvexWeightSeq_of_tendsto_quotSeq {M : ℕ → ℝ} (hLC : IsLogConvexSeq M)
    (h0 : M 0 = 1) (ht : Tendsto (quotSeq M) atTop atTop) : IsLogConvexWeightSeq M := by
  rw [isLogConvexWeightSeq_iff, isWeightSeq_iff]
  refine ⟨⟨hLC.pos, h0, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩, hLC⟩
  set K : ℝ := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ht (2 * K)
  have hlim := tendsto_const_rpow_inv_nat
    (div_pos (hLC.pos N) (pow_pos (by positivity : 0 < 2 * K) N))
  obtain ⟨P, hP⟩ :=
    eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max (max N P) 1, fun p hp ↦ ?_⟩
  exact (by linarith [le_max_left B 1] : B ≤ (1 / 2 : ℝ) * (2 * K)).trans
    ((mul_le_mul_of_nonneg_right
      (hP p (le_trans (le_trans (le_max_right N P) (le_max_left _ 1)) hp)).le (by positivity)).trans
      (root_ge_of_quotSeq_ge hLC (by positivity) hN
        (le_trans (le_trans (le_max_left N P) (le_max_left _ 1)) hp)
        (le_trans (le_max_right _ 1) hp)))

/-! ### Section 2: Strong Logarithmic Convexity (`\eqref{stronglc}`) -/

/-- The factorial-divided sequence $m_p = M_p / p!$. -/
def factorialDivSeq (M : ℕ → ℝ) (p : ℕ) : ℝ := M p / (p.factorial : ℝ)

theorem factorialDivSeq_def (M : ℕ → ℝ) (p : ℕ) :
    factorialDivSeq M p = M p / (p.factorial : ℝ) := rfl

@[simp] theorem factorialDivSeq_apply (M : ℕ → ℝ) (p : ℕ) :
    factorialDivSeq M p = M p / (p.factorial : ℝ) := rfl

theorem factorialDivSeq_zero (M : ℕ → ℝ) : factorialDivSeq M 0 = M 0 := by simp

/-- For $p \ge 1$, `quotSeq (factorialDivSeq M) p = quotSeq M p / p`. -/
theorem quotSeq_factorialDivSeq (M : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    quotSeq (factorialDivSeq M) p = quotSeq M p / (p : ℝ) := by
  cases p with
  | zero => omega
  | succ n =>
    rw [quotSeq_succ, quotSeq_succ, factorialDivSeq_apply, factorialDivSeq_apply,
      Nat.factorial_succ, Nat.cast_mul]
    have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp

/-- Strong logarithmic convexity: logarithmic convexity of $m_p = M_p / p!$. -/
def IsStronglyLogConvexSeq (M : ℕ → ℝ) : Prop := IsLogConvexSeq (factorialDivSeq M)

@[simp] theorem isStronglyLogConvexSeq_iff (M : ℕ → ℝ) :
    IsStronglyLogConvexSeq M ↔ IsLogConvexSeq (factorialDivSeq M) := Iff.rfl

/-- A sequence is strongly log-convex iff it is positive and `p ↦ quotSeq M p / p` is monotone
on `Set.Ici 1`. -/
theorem isStronglyLogConvexSeq_iff_monotoneOn (M : ℕ → ℝ) :
    IsStronglyLogConvexSeq M ↔
      (∀ p, 0 < M p) ∧ MonotoneOn (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) (Set.Ici 1) := by
  rw [isStronglyLogConvexSeq_iff]
  constructor
  · intro hM
    refine ⟨fun p ↦ (div_pos_iff_of_pos_right
      (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp (hM.pos p), fun a ha b hb hab ↦ ?_⟩
    dsimp only; rw [← quotSeq_factorialDivSeq M ha, ← quotSeq_factorialDivSeq M hb]
    exact hM.monotoneOn_quotSeq ha hb hab
  · rintro ⟨hpos, hmono⟩
    refine isLogConvexSeq_of_monotoneOn_quotSeq
      (fun p ↦ div_pos (hpos p) (Nat.cast_pos.mpr (Nat.factorial_pos p))) fun a ha b hb hab ↦ ?_
    rw [quotSeq_factorialDivSeq M ha, quotSeq_factorialDivSeq M hb]; exact hmono ha hb hab

/-- Every strongly log-convex sequence is log-convex. -/
theorem IsStronglyLogConvexSeq.isLogConvexSeq {M : ℕ → ℝ} (hM : IsStronglyLogConvexSeq M) :
    IsLogConvexSeq M := by
  obtain ⟨hpos, hmono⟩ := (isStronglyLogConvexSeq_iff_monotoneOn M).mp hM
  refine isLogConvexSeq_of_monotoneOn_quotSeq hpos fun a ha b hb hab ↦ ?_
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hqb : 0 ≤ quotSeq M b := by
    rw [quotSeq_of_pos M hb1]; exact div_nonneg (hpos b).le (hpos (b - 1)).le
  exact (div_le_div_iff_of_pos_right haR).mp
    ((hmono ha hb hab).trans (div_le_div_of_nonneg_left hqb haR (Nat.cast_le.mpr hab)))

/-- Lower bound `quotSeq M 1 ≤ (M p / p!) ^ (p⁻¹)` for normalized strongly log-convex `M`. -/
theorem IsStronglyLogConvexSeq.quotSeq_one_le_root_factorialDiv {M : ℕ → ℝ}
    (hM : IsStronglyLogConvexSeq M) (h0 : M 0 = 1) {p : ℕ} (hp : 1 ≤ p) :
    quotSeq M 1 ≤ (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹) := by
  have hmono := monotoneOn_root hM (by simpa using h0) (le_rfl : 1 ≤ 1) hp hp
  simpa [factorialDivSeq_apply, quotSeq_succ, h0] using hmono

private lemma monotone_zero_quotSeq {M : ℕ → ℝ} (hM : IsLogConvexSeq M) :
    Monotone (fun p : ℕ ↦ if p = 0 then 0 else quotSeq M p) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0 <;> simp [hb, (hM.quotSeq_pos b).le]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact hM.monotoneOn_quotSeq (Nat.one_le_iff_ne_zero.mpr ha) (Nat.one_le_iff_ne_zero.mpr hb) hab

private lemma exists_pos_tendsto_of_bddAbove_logConvex {M : ℕ → ℝ} (hM : IsLogConvexSeq M)
    (h0 : M 0 = 1) (hb : BddAbove (Set.range fun p : ℕ ↦ if p = 0 then 0 else quotSeq M p)) :
    ∃ L > (0 : ℝ), Tendsto (quotSeq M) atTop (𝓝 L) ∧
      Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 L) := by
  set f : ℕ → ℝ := fun p ↦ if p = 0 then 0 else quotSeq M p
  set L : ℝ := ⨆ p : ℕ, f p
  have hLpos : 0 < L := lt_of_lt_of_le (hM.quotSeq_pos 1) (by simpa [f] using le_ciSup hb 1)
  have hqL : Tendsto (quotSeq M) atTop (𝓝 L) :=
    (tendsto_atTop_ciSup (monotone_zero_quotSeq hM) hb).congr'
      (eventually_atTop.mpr ⟨1, fun p hp ↦ by simp [show p ≠ 0 by omega]⟩)
  refine ⟨L, hLpos, hqL, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hbL ↦ ?_⟩⟩
  · by_cases ha0 : a < 0
    · exact Eventually.of_forall fun p ↦ lt_of_lt_of_le ha0 (Real.rpow_nonneg (hM.pos p).le _)
    · push Not at ha0; let c : ℝ := (a + L) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hcL : c < L := by dsimp [c]; linarith
      have hcpos : 0 < c := lt_of_le_of_lt ha0 hac
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hqL.eventually (Ioi_mem_nhds hcL))
      have hlim : Tendsto (fun p : ℕ ↦ (M N / c ^ N) ^ ((p : ℝ)⁻¹) * c) atTop (𝓝 c) := by
        simpa using (tendsto_const_rpow_inv_nat (div_pos (hM.pos N) (pow_pos hcpos N))).mul_const c
      obtain ⟨P, hP⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hac))
      exact eventually_atTop.mpr ⟨max (max N P) 1, fun p hp ↦
        (hP p (le_trans (le_trans (le_max_right N P) (le_max_left _ 1)) hp)).trans_le
          (root_ge_of_quotSeq_ge hM hcpos (fun k hk ↦ (hN k hk).le)
            (le_trans (le_trans (le_max_left N P) (le_max_left _ 1)) hp)
            (le_trans (le_max_right _ 1) hp))⟩
  · refine eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩
    have hfp : f p ≤ L := le_ciSup hb p
    simp only [f, show p ≠ 0 by omega, ↓reduceIte] at hfp
    exact (hM.root_le_quotSeq h0 hp).trans_lt (hfp.trans_lt hbL)

private lemma tendsto_atTop_of_not_bddAbove_logConvex {M : ℕ → ℝ} (hM : IsLogConvexSeq M)
    (h0 : M 0 = 1) (hnb : ¬ BddAbove (Set.range fun p : ℕ ↦ if p = 0 then 0 else quotSeq M p)) :
    Tendsto (quotSeq M) atTop atTop ∧ Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  set f : ℕ → ℝ := fun p ↦ if p = 0 then 0 else quotSeq M p
  have hf_top : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    by_contra h; push Not at h; apply hnb
    refine ⟨B, fun _ ⟨p, hp⟩ ↦ ?_⟩
    obtain ⟨k, hpk, hfk⟩ := h p; exact hp ▸ (monotone_zero_quotSeq hM hpk).trans hfk.le
  have hq_top : Tendsto (quotSeq M) atTop atTop :=
    hf_top.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ by simp [f, show p ≠ 0 by omega]⟩)
  exact ⟨hq_top, (isLogConvexWeightSeq_of_tendsto_quotSeq hM h0 hq_top).isWeightSeq.tendsto_root⟩

private lemma range_quot_div_eq (M : ℕ → ℝ) :
    (fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq M p / (p : ℝ)) =
      (fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq (factorialDivSeq M) p) := by
  ext p; by_cases hp : p = 0
  · simp [hp]
  · simp [hp, quotSeq_factorialDivSeq M (show 1 ≤ p by omega)]

/-- For normalized strongly log-convex `M`, boundedness of `μ_p / p` is equivalent to boundedness
of `(M_p / p!)^(1/p)`. -/
theorem IsStronglyLogConvexSeq.bddAbove_iff {M : ℕ → ℝ} (hM : IsStronglyLogConvexSeq M)
    (h0 : M 0 = 1) :
    BddAbove (Set.range fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq M p / (p : ℝ)) ↔
      BddAbove (Set.range fun p : ℕ ↦
        if p = 0 then (0 : ℝ) else (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹)) := by
  rw [range_quot_div_eq M]
  have hMlc : IsLogConvexSeq (factorialDivSeq M) := (isStronglyLogConvexSeq_iff M).mp hM
  constructor
  · rintro ⟨C, hC⟩; refine ⟨max C 0, fun _ ⟨p, hp⟩ ↦ hp ▸ ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceIte]
      have h1 : (factorialDivSeq M p) ^ ((p : ℝ)⁻¹) ≤ quotSeq (factorialDivSeq M) p :=
        hMlc.root_le_quotSeq (by simpa using h0) (by omega)
      exact (h1.trans (by simpa [hp0] using hC ⟨p, rfl⟩)).trans (le_max_left C 0)
  · intro hb; by_contra hnb
    obtain ⟨C, hC⟩ := hb
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
      (tendsto_atTop_of_not_bddAbove_logConvex hMlc (by simpa using h0) hnb).2 (C + 1)
    have h1 := hN (max N 1) (le_max_left N 1); rw [factorialDivSeq_apply] at h1
    have h2 : (M (max N 1) / ((max N 1).factorial : ℝ)) ^ (((max N 1 : ℕ) : ℝ)⁻¹) ≤ C := by
      simpa [show max N 1 ≠ 0 by omega] using hC ⟨max N 1, rfl⟩
    linarith

/-- `\eqref{stronglc}` (finite case): if `μ_p / p` is bounded above for normalized strongly
log-convex `M`, then `μ_p / p` and `(M_p / p!)^(1/p)` share a positive limit `L > 0`. -/
theorem IsStronglyLogConvexSeq.exists_pos_tendsto_of_bddAbove {M : ℕ → ℝ}
    (hM : IsStronglyLogConvexSeq M) (h0 : M 0 = 1)
    (hb : BddAbove (Set.range fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq M p / (p : ℝ))) :
    ∃ L > (0 : ℝ), Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun p : ℕ ↦ (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹)) atTop (𝓝 L) := by
  rw [range_quot_div_eq M] at hb
  have hMlc : IsLogConvexSeq (factorialDivSeq M) := (isStronglyLogConvexSeq_iff M).mp hM
  obtain ⟨L, hLpos, hq, hr⟩ :=
    exists_pos_tendsto_of_bddAbove_logConvex hMlc (by simpa using h0) hb
  exact ⟨L, hLpos,
    hq.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ quotSeq_factorialDivSeq M hp⟩), hr⟩

/-- `\eqref{stronglc}` (infinite case): if `μ_p / p` is unbounded above for normalized strongly
log-convex `M`, then both `μ_p / p` and `(M_p / p!)^(1/p)` diverge to `+∞`. -/
theorem IsStronglyLogConvexSeq.tendsto_atTop_of_not_bddAbove {M : ℕ → ℝ}
    (hM : IsStronglyLogConvexSeq M) (h0 : M 0 = 1)
    (hnb : ¬ BddAbove (Set.range fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq M p / (p : ℝ))) :
    Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop atTop ∧
      Tendsto (fun p : ℕ ↦ (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  rw [range_quot_div_eq M] at hnb
  have hMlc : IsLogConvexSeq (factorialDivSeq M) := (isStronglyLogConvexSeq_iff M).mp hM
  obtain ⟨hq, hr⟩ := tendsto_atTop_of_not_bddAbove_logConvex hMlc (by simpa using h0) hnb
  exact ⟨hq.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ quotSeq_factorialDivSeq M hp⟩), hr⟩

/-! ### Section 3: Moderate Growth and Quotient-Root Equivalences -/

/-- For positive normalized sequences, `HasModerateGrowth M` is equivalent to
$\exists C \ge 1,\ \forall p, q,\ M_{p+q} \le C^{p+q} M_p M_q$. -/
theorem hasModerateGrowth_iff_pow_add {M : ℕ → ℝ} (hpos : ∀ p, 0 < M p) (h0 : M 0 = 1) :
    HasModerateGrowth M ↔ ∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q) * M p * M q := by
  rw [hasModerateGrowth_iff]
  constructor
  · rintro ⟨C, hC, h⟩; refine ⟨C ^ 2, one_le_pow₀ hC, fun p q ↦ ?_⟩
    by_cases hpq : p + q = 0
    · simp [show p = 0 by omega, show q = 0 by omega, h0]
    · have hpow : C ^ (p + q + 1) ≤ (C ^ 2) ^ (p + q) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
      exact (h p q).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (hpos p).le) (hpos q).le)
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun p q ↦ (h p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.le_succ _)) (hpos p).le) (hpos q).le)⟩

/-- `\eqref{quotientrootcompprop}`: for a log-convex weight sequence, `HasModerateGrowth M` iff
$\exists A \ge 1,\ \forall p \ge 1,\ \mu_p \le A M_p^{1/p}$. -/
theorem hasModerateGrowth_iff_quot_le_root {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    HasModerateGrowth M ↔ ∃ A ≥ (1 : ℝ), ∀ p ≥ 1, quotSeq M p ≤ A * (M p) ^ ((p : ℝ)⁻¹) := by
  rw [hasModerateGrowth_iff_pow_add hM.pos hM.zero_eq]
  constructor
  · rintro ⟨C, hC, h⟩; refine ⟨C ^ 2, one_le_pow₀ hC, fun p hp ↦ ?_⟩
    have hprod : (quotSeq M p) ^ p ≤ ∏ j ∈ Finset.Ioc p (2 * p), quotSeq M j := by
      simpa [show 2 * p - p = p by omega] using pow_le_prod_Ioc hM.isLogConvexSeq (b := 2 * p) hp
    have h2p : M p * (quotSeq M p) ^ p ≤ (C ^ 2) ^ p * M p * M p :=
      (mul_le_mul_of_nonneg_left hprod (hM.pos p).le).trans
        ((by rw [mul_prod_Ioc_quotSeq hM.ne_zero (by omega), two_mul] :
          M p * ∏ j ∈ Finset.Ioc p (2 * p), quotSeq M j = M (p + p)) ▸
          (h p p).trans_eq (by rw [← two_mul, pow_mul]))
    have hpow : (quotSeq M p) ^ p ≤ (C ^ 2) ^ p * M p :=
      le_of_mul_le_mul_right (by linarith) (hM.pos p)
    have hr := Real.rpow_le_rpow (pow_nonneg (hM.quotSeq_pos p).le p) hpow
      (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rwa [rpow_inv_nat_pow (hM.quotSeq_pos p).le hp,
      Real.mul_rpow (by positivity) (hM.pos p).le, rpow_inv_nat_pow (by positivity) hp] at hr
  · rintro ⟨A, hA, h⟩; refine ⟨A, hA, fun p q ↦ ?_⟩
    by_cases hp0 : p = 0
    · subst hp0; simpa [hM.zero_eq] using mul_le_mul_of_nonneg_right (one_le_pow₀ hA) (hM.pos q).le
    by_cases hq0 : q = 0
    · subst hq0; simpa [hM.zero_eq] using mul_le_mul_of_nonneg_right (one_le_pow₀ hA) (hM.pos p).le
    have half : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        (M (a + b)) ^ ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ≤ A ^ b * M a := fun a b ha hb ↦ by
      set N := a + b
      have hNR : (a : ℝ) + (b : ℝ) = (N : ℝ) := by simp [N]
      have hNRpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
      have hprod : ∏ j ∈ Finset.Ioc a N, quotSeq M j ≤ (quotSeq M N) ^ b := by
        simpa [N] using prod_Ioc_le_pow hM.isLogConvexSeq ha (Nat.le_add_right a b)
      have hqN : (quotSeq M N) ^ b ≤ A ^ b * (M N) ^ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) :=
        (pow_le_pow_left₀ (hM.quotSeq_pos N).le (h N (by omega)) b).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast ((M N) ^ ((N : ℝ)⁻¹)) b,
            ← Real.rpow_mul (hM.pos N).le, inv_mul_eq_div, hNR])
      have hMN : M N ≤ (A ^ b * M a) * (M N) ^ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) := by
        calc M N = M a * ∏ j ∈ Finset.Ioc a N, quotSeq M j :=
              (mul_prod_Ioc_quotSeq hM.ne_zero (Nat.le_add_right a b)).symm
          _ ≤ M a * (A ^ b * (M N) ^ ((b : ℝ) / ((a : ℝ) + (b : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hprod.trans hqN) (hM.pos a).le
          _ = (A ^ b * M a) * (M N) ^ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) := by ring
      have hsplit : (M N) ^ ((a : ℝ) / ((a : ℝ) + (b : ℝ))) *
          (M N) ^ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) = M N := by
        rw [← Real.rpow_add (hM.pos N), ← add_div, div_self hNRpos.ne', Real.rpow_one]
      exact le_of_mul_le_mul_right (hsplit.le.trans hMN) (Real.rpow_pos_of_pos (hM.pos N) _)
    have hmul := mul_le_mul (half p q (by omega) (by omega))
      (by simpa [add_comm] using half q p (by omega) (by omega))
      (Real.rpow_nonneg (hM.pos _).le _) (mul_nonneg (pow_nonneg (by linarith) q) (hM.pos p).le)
    have hpqpos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast (show 0 < p + q by omega)
    have hL : (M (p + q)) ^ ((p : ℝ) / ((p : ℝ) + (q : ℝ))) *
        (M (p + q)) ^ ((q : ℝ) / ((p : ℝ) + (q : ℝ))) = M (p + q) := by
      rw [← Real.rpow_add (hM.pos _), ← add_div, div_self hpqpos.ne', Real.rpow_one]
    have hR : A ^ q * M p * (A ^ p * M q) = A ^ (p + q) * M p * M q := by rw [pow_add]; ring
    rwa [hL, hR] at hmul

/-! ### Section 4: Growth Relations, Rescaling, Gevrey Scale, and Stirling Bounds -/

/-- For positive sequences, `SeqPreceq M N` iff `∃ C h ≥ 1, ∀ p, M p ≤ C * h ^ p * N p` (with
`C = 1` when `M 0 = N 0`). -/
theorem seqPreceq_iff_pow_le {M N : ℕ → ℝ} (hM : ∀ p, 0 < M p) (hN : ∀ p, 0 < N p)
    (hM0 : M 0 = 1) (hN0 : N 0 = 1) :
    SeqPreceq M N ↔ ∃ h ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ h ^ p * N p := by
  rw [seqPreceq_iff]
  constructor
  · rintro ⟨C, hC, hle⟩; refine ⟨max C 1, le_max_right C 1, fun p ↦ ?_⟩
    cases p with
    | zero => simp [hM0, hN0]
    | succ n =>
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg (hM _).le (hN _).le) _)
        ((hle (n + 1) (Nat.succ_pos n)).trans (le_max_left C 1)) (n + 1)
      rwa [rpow_nat_inv_pow (div_nonneg (hM _).le (hN _).le) (Nat.succ_pos n),
        div_le_iff₀ (hN _)] at h1
  · rintro ⟨h, hh, hle⟩; refine ⟨h, by linarith, fun p hp ↦ ?_⟩
    have hdiv : M p / N p ≤ h ^ p := (div_le_iff₀ (hN p)).mpr (hle p)
    exact (Real.rpow_le_rpow (div_nonneg (hM p).le (hN p).le) hdiv (by positivity)).trans_eq
      (rpow_inv_nat_pow (by linarith) hp)

/-- Moderate growth is preserved under `SeqEquiv` for positive normalized sequences. -/
theorem hasModerateGrowth_iff_of_seqEquiv {M N : ℕ → ℝ} (hMN : SeqEquiv M N) (hM : ∀ p, 0 < M p)
    (hN : ∀ p, 0 < N p) (hM0 : M 0 = 1) (hN0 : N 0 = 1) :
    HasModerateGrowth M ↔ HasModerateGrowth N := by
  have imp : ∀ {A B : ℕ → ℝ}, SeqEquiv A B → (∀ p, 0 < A p) → (∀ p, 0 < B p) →
      A 0 = 1 → B 0 = 1 → HasModerateGrowth A → HasModerateGrowth B :=
    fun {A B} hAB hA hB hA0 hB0 hmg ↦ by
      rw [seqEquiv_iff] at hAB
      obtain ⟨C₁, hC₁, h1⟩ := (seqPreceq_iff_pow_le hA hB hA0 hB0).mp hAB.1
      obtain ⟨C₂, hC₂, h2⟩ := (seqPreceq_iff_pow_le hB hA hB0 hA0).mp hAB.2
      obtain ⟨C, hC, h3⟩ := (hasModerateGrowth_iff_pow_add hA hA0).mp hmg
      rw [hasModerateGrowth_iff_pow_add hB hB0]
      refine ⟨C₁ * C₂ * C,
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁ hC₂) hC, fun p q ↦ ?_⟩
      have hABpq : A p * A q ≤ (C₁ ^ p * B p) * (C₁ ^ q * B q) :=
        mul_le_mul (h1 p) (h1 q) (hA q).le (mul_nonneg (pow_nonneg (by linarith) p) (hB p).le)
      have h3' : A (p + q) ≤ C ^ (p + q) * (A p * A q) := by rw [← mul_assoc]; exact h3 p q
      exact (h2 (p + q)).trans ((mul_le_mul_of_nonneg_left
        (h3'.trans (mul_le_mul_of_nonneg_left hABpq (pow_nonneg (by linarith) _)))
        (pow_nonneg (by linarith) _)).trans_eq (by rw [mul_pow, mul_pow, pow_add C₁]; ring))
  exact ⟨imp hMN hM hN hM0 hN0, imp hMN.symm hN hM hN0 hM0⟩

/-- For positive sequences, `SeqTriangle M N` iff $\forall h > 0,\ \exists C \ge 1,\
M_p \le C h^p N_p$. -/
theorem seqTriangle_iff_forall_le {M N : ℕ → ℝ} (hM : ∀ p, 0 < M p) (hN : ∀ p, 0 < N p) :
    SeqTriangle M N ↔ ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ C * h ^ p * N p := by
  rw [seqTriangle_iff]
  constructor
  · intro hT h hh
    obtain ⟨P, hP⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds hh))
    set C : ℝ := 1 + ∑ k ∈ Finset.range (max P 1), M k / (h ^ k * N k)
    have hsum : 0 ≤ ∑ k ∈ Finset.range (max P 1), M k / (h ^ k * N k) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (hM k).le (mul_nonneg (pow_nonneg hh.le k) (hN k).le)
    refine ⟨C, by linarith, fun p ↦ ?_⟩
    by_cases hp : p < max P 1
    · have hle : M p / (h ^ p * N p) ≤ C := by
        linarith [Finset.single_le_sum (f := fun k ↦ M k / (h ^ k * N k))
          (fun k _ ↦ div_nonneg (hM k).le (mul_nonneg (pow_nonneg hh.le k) (hN k).le))
          (Finset.mem_range.mpr hp)]
      rw [div_le_iff₀ (mul_pos (pow_pos hh p) (hN p))] at hle; linarith
    · have hdiv0 : 0 ≤ M p / N p := div_nonneg (hM p).le (hN p).le
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hdiv0 _)
        (hP p (le_trans (le_max_left P 1) (not_lt.mp hp))).le p
      rw [rpow_nat_inv_pow hdiv0 (le_trans (le_max_right P 1) (not_lt.mp hp)),
        div_le_iff₀ (hN p)] at h1
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ C)
        (mul_nonneg (pow_nonneg hh.le p) (hN p).le)
      linarith
  · intro hall; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨C, hC, hle⟩ := hall (ε / 2) (half_pos hε)
    obtain ⟨P, hP⟩ := eventually_atTop.mp
      ((tendsto_const_rpow_inv_nat (lt_of_lt_of_le zero_lt_one hC)).eventually
        (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    refine ⟨max P 1, fun p hp ↦ ?_⟩
    have hdiv0 : 0 ≤ M p / N p := div_nonneg (hM p).le (hN p).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hdiv0 _)]
    calc (M p / N p) ^ ((p : ℝ)⁻¹) ≤ (C * (ε / 2) ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow hdiv0 ((div_le_iff₀ (hN p)).mpr (hle p)) (by positivity)
      _ = C ^ ((p : ℝ)⁻¹) * (ε / 2) := by
          rw [Real.mul_rpow (by linarith) (by positivity),
            rpow_inv_nat_pow (by positivity) (le_trans (le_max_right P 1) hp)]
      _ < 2 * (ε / 2) :=
          mul_lt_mul_of_pos_right (hP p (le_trans (le_max_left P 1) hp)) (half_pos hε)
      _ = ε := by ring

/-- Strict domination `SeqTriangle M N` implies `SeqPreceq M N`. -/
theorem seqTriangle_to_seqPreceq {M N : ℕ → ℝ} (h : SeqTriangle M N) : SeqPreceq M N := by
  rw [seqTriangle_iff] at h; rw [seqPreceq_iff]
  obtain ⟨P, hP⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds zero_lt_one))
  set C : ℝ := 1 + ∑ k ∈ Finset.range P, |(M k / N k) ^ ((k : ℝ)⁻¹)|
  have hsum : 0 ≤ ∑ k ∈ Finset.range P, |(M k / N k) ^ ((k : ℝ)⁻¹)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C, by linarith, fun p _ ↦ ?_⟩
  by_cases hp : p < P
  · exact (le_abs_self _).trans (by
      linarith [Finset.single_le_sum (f := fun k ↦ |(M k / N k) ^ ((k : ℝ)⁻¹)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hp)])
  · exact (hP p (not_lt.mp hp)).le.trans (by linarith)

/-- No everywhere-nonzero sequence strictly dominates itself. -/
theorem not_seqTriangle_self {M : ℕ → ℝ} (hM : ∀ p, M p ≠ 0) : ¬ SeqTriangle M M := fun h ↦ by
  rw [seqTriangle_iff] at h
  have h1 : Tendsto (fun p : ℕ ↦ (M p / M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun p _ ↦ by simp [div_self (hM p)]⟩)
  exact one_ne_zero (tendsto_nhds_unique h1 h)

/-- For $c \ne 0$ and $p \ge 1$, scaling multiplies ratios by $c$. -/
theorem quotSeq_scaleSeq (M : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    quotSeq (scaleSeq M c) p = c * quotSeq M p := by
  cases p with
  | zero => omega
  | succ n =>
    rw [quotSeq_succ, quotSeq_succ, scaleSeq_apply, scaleSeq_apply, pow_succ']; field_simp

/-- Positive scaling preserves `IsWeightSeq`. -/
theorem isWeightSeq_scaleSeq {M : ℕ → ℝ} (hM : IsWeightSeq M) {c : ℝ} (hc : 0 < c) :
    IsWeightSeq (scaleSeq M c) := by
  rw [isWeightSeq_iff]
  refine ⟨fun p ↦ mul_pos (pow_pos hc p) (hM.pos p), by simp [hM.zero_eq], ?_⟩
  refine (hM.tendsto_root.const_mul_atTop hc).congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  dsimp only
  rw [scaleSeq_apply, Real.mul_rpow (pow_nonneg hc.le p) (hM.pos p).le, rpow_inv_nat_pow hc.le hp]

/-- Positive scaling preserves `IsLogConvexSeq`. -/
theorem isLogConvexSeq_scaleSeq {M : ℕ → ℝ} (hM : IsLogConvexSeq M) {c : ℝ} (hc : 0 < c) :
    IsLogConvexSeq (scaleSeq M c) := by
  rw [isLogConvexSeq_iff]
  refine ⟨fun p ↦ mul_pos (pow_pos hc p) (hM.pos p), fun p hp ↦ ?_⟩
  simp only [scaleSeq_apply]
  have hpow : (c ^ p) ^ 2 = c ^ (p - 1) * c ^ (p + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [mul_pow, hpow]
  exact (mul_le_mul_of_nonneg_left (hM.sq_le hp) (by positivity)).trans_eq (by ring)

/-- Positive scaling preserves `IsLogConvexWeightSeq`. -/
theorem isLogConvexWeightSeq_scaleSeq {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    {c : ℝ} (hc : 0 < c) : IsLogConvexWeightSeq (scaleSeq M c) :=
  ⟨isWeightSeq_scaleSeq hM.isWeightSeq hc, isLogConvexSeq_scaleSeq hM.isLogConvexSeq hc⟩

/-- Positive scaling preserves `IsStronglyLogConvexSeq`. -/
theorem isStronglyLogConvexSeq_scaleSeq {M : ℕ → ℝ} (hM : IsStronglyLogConvexSeq M)
    {c : ℝ} (hc : 0 < c) : IsStronglyLogConvexSeq (scaleSeq M c) := by
  have hEq : factorialDivSeq (scaleSeq M c) = scaleSeq (factorialDivSeq M) c := by
    ext p; simp [factorialDivSeq_apply, scaleSeq_apply, mul_div_assoc]
  rw [isStronglyLogConvexSeq_iff, hEq]
  exact isLogConvexSeq_scaleSeq ((isStronglyLogConvexSeq_iff M).mp hM) hc

/-- Every positive sequence is growth-equivalent to its positive exponential scalings. -/
theorem seqEquiv_scaleSeq {M : ℕ → ℝ} (hM : ∀ p, 0 < M p) {c : ℝ} (hc : 0 < c) :
    SeqEquiv M (scaleSeq M c) := by
  rw [seqEquiv_iff, seqPreceq_iff, seqPreceq_iff]
  refine ⟨⟨c⁻¹, inv_pos.mpr hc, fun p hp ↦ ?_⟩, ⟨c, hc, fun p hp ↦ ?_⟩⟩
  · rw [show M p / scaleSeq M c p = (c⁻¹) ^ p by
      rw [scaleSeq_apply, inv_pow]; field_simp [(hM p).ne', pow_ne_zero p hc.ne'],
      rpow_inv_nat_pow (inv_nonneg.mpr hc.le) hp]
  · rw [show scaleSeq M c p / M p = c ^ p by rw [scaleSeq_apply]; field_simp [(hM p).ne'],
      rpow_inv_nat_pow hc.le hp]

/-- `\eqref{stirling}` upper bound $p! \le p^p$ in `ℝ`. -/
theorem factorial_le_pow_self (p : ℕ) : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n)
        (by exact_mod_cast Nat.le_succ n) n) (Nat.cast_nonneg _))

/-- `\eqref{stirling}` lower bound $p^p \le e^p p!$ in `ℝ`. -/
theorem pow_self_le_exp_mul_factorial (p : ℕ) :
    (p : ℝ) ^ p ≤ Real.exp p * (p.factorial : ℝ) :=
  (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp
    ((Finset.single_le_sum (f := fun k ↦ (p : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg p) (p + 1)))

/-- `\eqref{quotientrootcomppropgen}`: for a log-convex weight sequence `M`, moderate growth
is equivalent to $\forall s \in \mathbb{R},\ \exists B \ge 1,\ \forall p \ge 1,\
\mu_p p^s \le B (M_p p!^s)^{1/p}$. -/
theorem hasModerateGrowth_iff_quot_mul_pow_le_root {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    HasModerateGrowth M ↔ ∀ s : ℝ, ∃ B ≥ (1 : ℝ), ∀ p ≥ 1,
      quotSeq M p * (p : ℝ) ^ s ≤ B * (M p * (p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) := by
  constructor
  · intro hmg s
    obtain ⟨A, hA, hquot⟩ := (hasModerateGrowth_iff_quot_le_root hM).mp hmg
    rcases le_or_gt s 0 with hs0 | hs0
    · refine ⟨A, hA, fun p hp ↦ ?_⟩
      have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hfac_le : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := factorial_le_pow_self p
      have hpow_le : (p : ℝ) ^ ((p : ℝ) * s) ≤ (p.factorial : ℝ) ^ s := by
        have h1 : (p.factorial : ℝ) ^ s ≥ ((p : ℝ) ^ p) ^ s :=
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.factorial_pos p)) hfac_le hs0
        rwa [← Real.rpow_natCast (p : ℝ) p, ← Real.rpow_mul hppos.le] at h1
      have hps : (p : ℝ) ^ s = ((p : ℝ) ^ ((p : ℝ) * s)) ^ ((p : ℝ)⁻¹) := by
        rw [← Real.rpow_mul hppos.le, mul_right_comm, mul_inv_cancel₀ hppos.ne', one_mul]
      have hps_rpow : ((p : ℝ) ^ ((p : ℝ) * s)) ^ ((p : ℝ)⁻¹) ≤
          ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hppos.le _) hpow_le (by positivity)
      calc quotSeq M p * (p : ℝ) ^ s
          ≤ A * (M p) ^ ((p : ℝ)⁻¹) * (p : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right (hquot p hp) (Real.rpow_nonneg hppos.le _)
        _ = A * ((M p) ^ ((p : ℝ)⁻¹) * ((p : ℝ) ^ ((p : ℝ) * s)) ^ ((p : ℝ)⁻¹)) := by
            rw [hps, mul_assoc]
        _ ≤ A * ((M p) ^ ((p : ℝ)⁻¹) * ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹)) := by
            gcongr
            exact Real.rpow_nonneg (hM.pos p).le _
        _ = A * (M p * (p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) := by
            rw [← Real.mul_rpow (hM.pos p).le (by positivity)]
    · refine ⟨A * Real.exp s, one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp hs0.le),
        fun p hp ↦ ?_⟩
      have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hfac := pow_self_le_exp_mul_factorial p
      have hL : (((p : ℝ) ^ p) ^ s) ^ ((p : ℝ)⁻¹) = (p : ℝ) ^ s := by
        rw [← Real.rpow_natCast (p : ℝ) p, ← Real.rpow_mul hppos.le,
          ← Real.rpow_mul hppos.le, mul_right_comm, mul_inv_cancel₀ hppos.ne', one_mul]
      have hr2 : ((Real.exp 1 ^ p * (p.factorial : ℝ)) ^ s) ^ ((p : ℝ)⁻¹) =
          Real.exp s * ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) := by
        rw [Real.mul_rpow (pow_nonneg (Real.exp_pos _).le p) (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (Real.exp 1) p, ← Real.rpow_mul (Real.exp_pos _).le,
          ← Real.rpow_mul (Real.exp_pos _).le, mul_right_comm, mul_inv_cancel₀ hppos.ne',
          one_mul, Real.exp_one_rpow]
      have hfac2 : (p : ℝ) ^ p ≤ Real.exp 1 ^ p * (p.factorial : ℝ) := by
        simpa [← Real.exp_nat_mul, mul_one] using hfac
      have hps : (p : ℝ) ^ s ≤ Real.exp s * ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) := by
        have hp2 := Real.rpow_le_rpow (by positivity)
          (Real.rpow_le_rpow (pow_nonneg hppos.le p) hfac2 hs0.le)
          (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        rwa [hL, hr2] at hp2
      calc quotSeq M p * (p : ℝ) ^ s
          ≤ A * (M p) ^ ((p : ℝ)⁻¹) * (Real.exp s * ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹)) :=
            mul_le_mul (hquot p hp) hps (Real.rpow_nonneg hppos.le _)
              (mul_nonneg (by linarith) (Real.rpow_nonneg (hM.pos p).le _))
        _ = (A * Real.exp s) * ((M p) ^ ((p : ℝ)⁻¹) * ((p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹)) := by
            ring
        _ = (A * Real.exp s) * (M p * (p.factorial : ℝ) ^ s) ^ ((p : ℝ)⁻¹) := by
            rw [← Real.mul_rpow (hM.pos p).le (by positivity)]
  · intro hall
    rw [hasModerateGrowth_iff_quot_le_root hM]
    obtain ⟨B, hB, h⟩ := hall 0
    refine ⟨B, hB, fun p hp ↦ ?_⟩
    simpa using h p hp

/-- Every Gevrey sequence with $s \ge 1$ is strongly log-convex. -/
theorem isStronglyLogConvexSeq_gevreySeq {s : ℝ} (hs : 1 ≤ s) :
    IsStronglyLogConvexSeq (gevreySeq s) := by
  rw [isStronglyLogConvexSeq_iff_monotoneOn]
  refine ⟨fun p ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s,
    fun a ha b hb hab ↦ ?_⟩
  have ha1 : 1 ≤ a := ha; have hb1 : 1 ≤ b := hb
  dsimp only; rw [quotSeq_gevreySeq s ha1, quotSeq_gevreySeq s hb1]
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hdiv : ∀ {x : ℝ}, 0 < x → x ^ s / x = x ^ (s - 1) := fun {x} hx ↦ by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hdiv haR, hdiv hbR]
  exact Real.rpow_le_rpow haR.le (Nat.cast_le.mpr hab) (by linarith)

/-- Every Gevrey sequence with $s > 0$ has moderate growth. -/
theorem hasModerateGrowth_gevreySeq {s : ℝ} (hs : 0 < s) : HasModerateGrowth (gevreySeq s) := by
  have hpos : ∀ p, 0 < gevreySeq s p := fun p ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s
  rw [hasModerateGrowth_iff_pow_add hpos (by simp)]
  refine ⟨(2 : ℝ) ^ s, Real.one_le_rpow one_le_two hs.le, fun p q ↦ ?_⟩
  have hfac :
      ((p + q).factorial : ℝ) ≤ (2 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ) := by
    have hnat : (p + q).factorial ≤ 2 ^ (p + q) * p.factorial * q.factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial p q]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (p + q) q))
    exact_mod_cast hnat
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac hs.le).trans_eq (by
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
      mul_comm ((p + q : ℕ) : ℝ) s, Real.rpow_mul zero_le_two, Real.rpow_natCast]; rfl)

/-- Strict Gevrey dominance $G^s \triangleleft G^t$ whenever $s < t$. -/
theorem seqTriangle_gevreySeq {s t : ℝ} (hst : s < t) :
    SeqTriangle (gevreySeq s) (gevreySeq t) := by
  rw [seqTriangle_iff]
  have hroot : Tendsto (fun p : ℕ ↦ (p.factorial : ℝ) ^ ((p : ℝ)⁻¹)) atTop atTop :=
    (isLCWeightSeq_gevreySeq zero_lt_one).isWeightSeq.tendsto_root.congr fun p ↦ by simp
  refine (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (sub_pos.mpr hst)).comp hroot)).congr'
    (eventually_atTop.mpr ⟨1, fun p _ ↦ ?_⟩)
  have hf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  simp only [Function.comp_apply, gevreySeq_apply]
  rw [← Real.rpow_sub hf, ← Real.rpow_mul hf.le, ← Real.rpow_mul hf.le, ← Real.rpow_neg hf.le]
  congr 1; ring

/-- Stirling asymptotic limit
$\sqrt{p} \cdot \frac{p^p}{e^p p!} \to \frac{1}{\sqrt{2\pi}}$ as $p \to \infty$. -/
theorem tendsto_sqrt_mul_pow_self_div_exp_mul_factorial :
    Tendsto (fun p : ℕ ↦ Real.sqrt p * ((p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have h1 : Tendsto (fun p : ℕ ↦ (Real.sqrt 2 * Stirling.stirlingSeq p)⁻¹) atTop
      (𝓝 (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)).inv₀ (by positivity)
  have heq : (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ = 1 / Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul zero_le_two, one_div]
  rw [heq] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  rw [Stirling.stirlingSeq, Real.sqrt_mul zero_le_two, div_pow,
    show (Real.exp 1) ^ p = Real.exp p by rw [← Real.exp_nat_mul, mul_one]]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqp : Real.sqrt p ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  have hexp0 : Real.exp p ≠ 0 := Real.exp_ne_zero p
  have hpp0 : (p : ℝ) ^ p ≠ 0 := pow_ne_zero p hp0
  field_simp [hfac0, hsq2, hsqp, hexp0, hpp0]

/-- Stirling decay limit $\frac{p^p}{e^p p!} \to 0$ as $p \to \infty$. -/
theorem tendsto_pow_self_div_exp_mul_factorial :
    Tendsto (fun p : ℕ ↦ (p : ℝ) ^ p / (Real.exp p * (p.factorial : ℝ))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun p : ℕ ↦ (Real.sqrt p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod := hsqrt.mul tendsto_sqrt_mul_pow_self_div_exp_mul_factorial
  rw [zero_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))), one_mul]

end Papers.arxiv_2610_11902
