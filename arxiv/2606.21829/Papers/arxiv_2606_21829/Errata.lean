module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21829.HahnSols

/-!
# Explicit Counterexamples for Source Discrepancies (Part I)

This module proves explicit, standard-Lean-axioms-only counterexamples for the source
discrepancies in §2 and §4–§5.3 documented in `README.md` (`## Formalization Notes`):

1. `prop:equaltozerosols` (`GLV.tex:312-318`): counterexamples over `ℕ` (`S = {y₀ y₂, y₁ y₂}` at
   `1 + t`, where `min_{M ∈ S} min_ord(M) = 0`) and over `ℝ` (`S = {y₂, y₂²}` at `t^{1/2}`).
2. Real `π_k` split (`GLV.tex:1080-1091`): `φ = 1 + t² + t^{5/2}` (`k = 2`) where splitting `ℕ`
   vs `ℝ \ ℕ` loses `t²` and alters `ord_t(d²φ/dt²)`; `1 + t²` violates `φ_{ℝ \ ℕ} ≠ 0`.
3. `|M|_{R,a}(z)` split (`GLV.tex:1167-1187`): `M = y₁`, `k = 2`, `a = 1`, `R = {0}`, `z = 3/2`
   yields `⊤` under the split formula instead of the true valuation `1/2`.
4. `⋂` vs `⋃` on `Y(S)`, `X(S)`, `Y_H(S)`, `X_H(S)`: explicit linear `P = y₀ + y₁ + y₂` with
   infinitely many elementary solutions missed by the intersection loci.
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Discrepancies in `prop:equaltozerosols`, real `π_k`, and `|M|_{R,a}` -/

section BasicCounterexamples

/-- Monomial `y₀ y₂ = e₀ + e₂`. -/
noncomputable def monY0Y2 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1

/-- Monomial `y₁ y₂ = e₁ + e₂`. -/
noncomputable def monY1Y2 : ℕ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1

private lemma monY0Y2_ne_monY1Y2 : monY0Y2 ≠ monY1Y2 := by
  intro h
  have h0 := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h
  simp [monY0Y2, monY1Y2] at h0

/-- Support set `S = {y₀ y₂, y₁ y₂}` of order `2` with `min_{M ∈ S} min_ord(M) = 0` while
`S.minOrder = 2`. -/
noncomputable def errataSupportZeroOrd : SupportSet where
  k := 2
  hk := by omega
  monomials := {monY0Y2, monY1Y2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm
      simp [monY0Y2] at h2
    · have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm
      simp [monY1Y2] at h2
  one_lt_card := by
    rw [Finset.card_pair monY0Y2_ne_monY1Y2]
    omega
  order_le := by
    intro M hM i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h <;>
        have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;> omega
    · rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h <;>
        have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;> omega
  exists_order_eq := ⟨monY0Y2, Finset.mem_insert_self _ _, by simp [monY0Y2]⟩

/-- Counterexample to `prop:equaltozerosols` (`GLV.tex:312-318`) over `ℕ`: for
`S = {y₀ y₂, y₁ y₂}`, `monY0Y2 0 ≠ 0` gives `min_ord(P) = 0` (so `prop:equaltozerosols`
predicts no nonzero polynomial yields `ord_t(P(φ)) = ∞`), yet `φ = 1 + t` (degree `1`) gives
`ord_t(P(φ)) = ⊤`. -/
theorem errata_equaltozerosols_nat :
    let P : errataSupportZeroOrd.monomials → ℤ := fun _ ↦ 0
    let φ : HahnSeries ℕ BoolSemifield := pairToBoolHahn ℕ {0, 1} ⊤
    monY0Y2 ∈ errataSupportZeroOrd.monomials ∧ monY0Y2 0 ≠ 0 ∧
      φ ≠ 0 ∧ 1 ∈ φ.support ∧ otdeInfOrd (Nat.castAddMonoidHom ℝ) P φ = ⊤ := by
  intro P φ
  have hM : monY0Y2 ∈ errataSupportZeroOrd.monomials := Finset.mem_insert_self _ _
  have hM0 : monY0Y2 0 ≠ 0 := by simp [monY0Y2]
  have hsupp : φ.support = {0, 1} := by
    rw [support_pairToBoolHahn_top]
    ext n; simp
  have h1 : 1 ∈ φ.support := by rw [hsupp]; simp
  have hne : φ ≠ 0 := fun h ↦ by rw [h, support_zero] at h1; exact h1
  have hminOrd : errataSupportZeroOrd.minOrder = 2 := by
    refine le_antisymm ?_ ?_
    · have hle : errataSupportZeroOrd.minOrder ≤ diffOrder monY0Y2 :=
        errataSupportZeroOrd.minOrder_le hM
      have hord2 : diffOrder monY0Y2 = 2 := by
        refine le_antisymm (diffOrder_le_iff.mpr fun i hi ↦ ?_)
          (le_diffOrder_of_ne_zero (by simp [monY0Y2] : monY0Y2 2 ≠ 0))
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h <;>
          have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;> omega
      omega
    · obtain ⟨M, hM', hEq⟩ := errataSupportZeroOrd.exists_eq_minOrder
      rw [← hEq]
      have hmem : M = monY0Y2 ∨ M = monY1Y2 := by
        simpa only [errataSupportZeroOrd, Finset.mem_insert, Finset.mem_singleton] using hM'
      rcases hmem with rfl | rfl
      · exact le_diffOrder_of_ne_zero (by simp [monY0Y2])
      · exact le_diffOrder_of_ne_zero (by simp [monY1Y2])
  have htop : otdeInfOrd (Nat.castAddMonoidHom ℝ) P φ = ⊤ := by
    rw [otdeInfOrd_eq_top_iff_nat, hminOrd, hsupp]
    intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> exact Set.mem_Iio.mpr (by omega)
  exact ⟨hM, hM0, hne, h1, htop⟩

/-- Support set `S = {y₂, y₂²}` of order `2` with `S.minOrder = 2`. -/
noncomputable def errataSupportOrderTwo : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 2 1, Finsupp.single 2 2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm; simp at h2
    · have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm; simp at h2
  one_lt_card := by
    have hne : Finsupp.single 2 1 ≠ Finsupp.single 2 2 := fun h ↦ by
      have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h; simp at h2
    rw [Finset.card_pair hne]; omega
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 1, Finset.mem_insert_self _ _, by simp⟩

/-- Counterexample to `prop:equaltozerosols` over `ℝ` (`GLV.tex:312-318, 915, 1152`):
for `S = {y₂, y₂²}`, every exponent of `φ = t^{1/2}` is strictly below `S.minOrder - 1 = 1`, yet
`ord_t(P(t^{1/2})) ≠ ⊤`. -/
theorem errata_equaltozerosols_real :
    let P : errataSupportOrderTwo.monomials → ℤ := fun _ ↦ 0
    let φ : HahnSeries ℝ BoolSemifield := HahnSeries.single (1 / 2 : ℝ) 1
    (∀ g ∈ φ.support, 0 ≤ g ∧ g < 1) ∧ otdeInfOrd (AddMonoidHom.id ℝ) P φ ≠ ⊤ := by
  intro P φ
  have hsupp : φ.support = {(1 / 2 : ℝ)} := support_single_of_ne one_ne_zero
  constructor
  · intro g hg; rw [hsupp, Set.mem_singleton_iff] at hg; subst hg; norm_num
  · rw [ne_eq, otdeInfOrd_eq_top_iff shift_real_exists (AddMonoidHom.id ℝ) P φ]
    intro hsub
    have hm : (1 / 2 : ℝ) ∈ φ.support := by rw [hsupp]; exact Set.mem_singleton _
    obtain ⟨n, _, hEq⟩ := hsub hm
    simp only [nsmul_eq_mul, mul_one] at hEq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at hEq
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith

/-- Counterexample to the real `π_k` formula (`GLV.tex:1080-1091`) for `k = 2`:
1. Splitting `ℕ` vs `ℝ \ ℕ` on `φ = 1 + t² + t^{5/2}` discards `t²` to produce `1 + t^{5/2}`,
   changing `ord_t(d²/dt²)` from `0` to `1/2`; our repaired `piK 2 φ` preserves `0`.
2. `ψ = 1 + t²` satisfies `ord_t(ψ) ∈ [1]` and `ψ ∉ P([1])`, yet `supp(ψ) \ ℕ = ∅`
   (refuting `GLV.tex:1082`). -/
theorem errata_real_piK_split :
    let φ : HahnSeries ℝ BoolSemifield :=
      HahnSeries.single (0 : ℝ) 1 + HahnSeries.single (2 : ℝ) 1 +
        HahnSeries.single (5 / 2 : ℝ) 1
    let φPaper : HahnSeries ℝ BoolSemifield := pairToBoolHahn ℝ {0} (WithTop.some (5 / 2 : ℝ))
    let ψ : HahnSeries ℝ BoolSemifield := pairToBoolHahn ℝ {0} (WithTop.some (2 : ℝ))
    (tropDeriv^[2] φ).orderTop = ((0 : ℝ) : WithTop ℝ) ∧
    (tropDeriv^[2] (piK 2 φ)).orderTop = ((0 : ℝ) : WithTop ℝ) ∧
    (tropDeriv^[2] φPaper).orderTop = ((1 / 2 : ℝ) : WithTop ℝ) ∧
    ¬ (ψ.support ⊆ (fun n : ℕ ↦ (n : ℝ)) '' Set.Iio 2) ∧
    (∀ r ∈ ψ.support, ∃ n : ℕ, (n : ℝ) = r) := by
  intro φ φPaper ψ
  have hsupp_φ : φ.support = {(0 : ℝ), 2, 5 / 2} := by
    ext r
    rw [support_bool_add, support_bool_add, support_single_of_ne one_ne_zero,
      support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have hder_φ : (tropDeriv^[2] φ).orderTop = ((0 : ℝ) : WithTop ℝ) := by
    have h0_mem : (0 : ℝ) ∈ (tropDeriv^[2] φ).support := by
      rw [mem_support_iterate_tropDeriv]
      refine ⟨?_, fun m hm hEq ↦ ?_⟩
      · rw [hsupp_φ]; simp
      · simp only [nsmul_eq_mul, mul_one, zero_add] at hEq
        norm_num at hEq
        have hlt : (m : ℝ) < 2 := Nat.cast_lt.mpr hm
        linarith
    have hle : ∀ g ∈ (tropDeriv^[2] φ).support, (0 : ℝ) ≤ g := by
      intro g hg
      rw [mem_support_iterate_tropDeriv] at hg
      have hg_mem := hg.1
      rw [hsupp_φ] at hg_mem
      simp only [nsmul_eq_mul, mul_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hg_mem
      norm_num at hg_mem
      rcases hg_mem with hEq | hEq | hEq
      · exfalso; apply hg.2 0 (by omega); simp; linarith
      · linarith
      · linarith
    exact HahnSeries.orderTop_eq_of_le h0_mem hle
  have hder_piK : (tropDeriv^[2] (piK 2 φ)).orderTop = ((0 : ℝ) : WithTop ℝ) := by
    have hMk : diffOrder (Finsupp.single 2 1) ≤ 2 := by rw [diffOrder_single 2 one_ne_zero]
    have h1 := orderTop_diffMonomialEval_piK shift_real_exists hMk φ
    rw [diffMonomialEval_single, pow_one, diffMonomialEval_single, pow_one] at h1
    exact h1.trans hder_φ
  have hder_paper : (tropDeriv^[2] φPaper).orderTop = ((1 / 2 : ℝ) : WithTop ℝ) := by
    have h0_mem : (1 / 2 : ℝ) ∈ (tropDeriv^[2] φPaper).support := by
      rw [mem_support_iterate_tropDeriv]
      refine ⟨?_, fun m hm hEq ↦ ?_⟩
      · rw [support_pairToBoolHahn_coe]; left
        simp only [nsmul_eq_mul, mul_one]; norm_num
      · simp only [nsmul_eq_mul, mul_one] at hEq
        norm_num at hEq
        have hlt : (m : ℝ) < 2 := Nat.cast_lt.mpr hm
        linarith
    have hle : ∀ g ∈ (tropDeriv^[2] φPaper).support, (1 / 2 : ℝ) ≤ g := by
      intro g hg
      rw [mem_support_iterate_tropDeriv] at hg
      have hg_mem := hg.1
      rw [support_pairToBoolHahn_coe] at hg_mem
      simp only [nsmul_eq_mul, mul_one, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_singleton] at hg_mem
      rcases hg_mem with hEq | ⟨n, rfl, hEq⟩
      · norm_num at hEq; linarith
      · exfalso; apply hg.2 0 (by omega)
        simp only [nsmul_eq_mul, mul_one]
        norm_num at hEq ⊢; linarith
    exact HahnSeries.orderTop_eq_of_le h0_mem hle
  have hsupp_ψ : ψ.support = {(2 : ℝ), 0} := by
    rw [support_pairToBoolHahn_coe]; ext r; simp
  refine ⟨hder_φ, hder_piK, hder_paper, ?_, ?_⟩
  · intro hsub
    have hm : (2 : ℝ) ∈ ψ.support := by rw [hsupp_ψ]; simp
    obtain ⟨n, hn, hEq⟩ := hsub hm
    have hn2 : n = 2 := Nat.cast_injective hEq
    have hlt : n < 2 := hn
    omega
  · intro r hr
    rw [hsupp_ψ] at hr
    rcases hr with rfl | rfl
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩

/-- Paper's split valuation `|M|_{R,a}(z) := |M_{\le a}|_R(\infty) + |M_{\ge a+1}|_\emptyset(z)`
(`GLV.tex:1167`). -/
noncomputable def paperSplitEvalAt (M : ℕ →₀ ℕ) (R : Finset ℕ) (a : ℕ)
    (z : WithTop ℝ) : WithTop ℝ :=
  evalAt (M.filter (· ≤ a)) R ⊤ + evalAt (M.filter (a + 1 ≤ ·)) ∅ z

/-- Counterexample to `|M|_{R,a}(z)` (`GLV.tex:1167-1187`): for `M = y₁`, `R = {0}`, `a = 1`,
`z = 3/2`, the paper's split formula evaluates to `⊤` (`|y₁|_{\{0\}}(\infty) = \infty`), whereas
`ord_t(E_{y₁}(1 + t^{3/2})) = |y₁|_{\{0\}}(3/2) = 1/2`. -/
theorem errata_split_evalAt :
    let M : ℕ →₀ ℕ := Finsupp.single 1 1
    let R : Finset ℕ := {0}
    let φ : HahnSeries ℝ BoolSemifield := pairToBoolHahn ℝ R (WithTop.some (3 / 2 : ℝ))
    paperSplitEvalAt M R 1 (WithTop.some (3 / 2 : ℝ)) = ⊤ ∧
    evalAt M R (WithTop.some (3 / 2 : ℝ)) = ((1 / 2 : ℝ) : WithTop ℝ) ∧
    (diffMonomialEval M φ).orderTop = ((1 / 2 : ℝ) : WithTop ℝ) := by
  intro M R φ
  have hM_le : M.filter (· ≤ 1) = M := by
    ext j; simp only [Finsupp.filter_apply, M, Finsupp.single_apply]
    split_ifs with h1 h2 <;> simp_all
  have hne : ¬ (R.filter (1 ≤ ·)).Nonempty := by
    rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp [R] at hx; omega
  have hsl : slopePart M R = 1 := by
    rw [slopePart_def, Finsupp.sum_single_index (by simp)]
    simp [hne]
  have hconst : constPart M R = -1 := by
    rw [constPart_def, Finsupp.sum_single_index (by simp)]
    simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · simp only [paperSplitEvalAt, hM_le, evalAt_top, hsl, one_ne_zero, ↓reduceIte, top_add]
  · simp only [evalAt_coe, hconst, hsl]
    congr 1; push_cast; norm_num
  · have hRk : R ⊆ Finset.range 2 := by simp [R]
    have hni : ¬ IsInitNat ℝ 2 (3 / 2 : ℝ) := by
      intro h; rcases isInitNat_real.mp h with ⟨n, _, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · norm_num at hn
      · have h1n : 1 ≤ n := hn0
        rcases eq_or_lt_of_le h1n with rfl | h2n
        · norm_num at hn
        · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
          linarith
    have hlt : ∀ n ∈ R, n • (1 : ℝ) < (3 / 2 : ℝ) := by
      intro n hn; simp only [Finset.mem_singleton, R] at hn; subst hn; norm_num
    have hpi := piK_pairToBoolHahn_coe hRk hni hlt
    have h0 : φ ≠ 0 := by
      intro h0
      have hsup := congrArg HahnSeries.support h0
      rw [support_pairToBoolHahn_coe, support_zero] at hsup
      exact (Set.insert_nonempty _ _).ne_empty hsup
    have hMk : diffOrder M ≤ 2 := by rw [diffOrder_single 1 one_ne_zero]; omega
    have hev := orderTop_diffMonomialEval_piK_eq_evalAt zero_lt_one shift_real_exists
      (AddMonoidHom.id ℝ) rfl hMk hpi h0
    have hid : ∀ x : WithTop ℝ, WithTop.map (AddMonoidHom.id ℝ) x = x := fun x ↦ by
      cases x <;> rfl
    rw [hid, hid, initFinset_pairToBoolHahn_coe zero_lt_one hRk hni,
      orderTop_tailSeries_pairToBoolHahn_coe hRk hni] at hev
    rw [hev, evalAt_coe, hconst, hsl]
    congr 1; push_cast; norm_num

end BasicCounterexamples

/-! ### 2. Intersection vs. union on `Y(S)`, `X(S)`, `Y_H(S)`, `X_H(S)` -/

section InitIntersectionCounterexample

/-- Linear homogeneous support set `S = {y₀, y₁, y₂}` of order `2`. -/
noncomputable def errataSupportOrder2Linear : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      [have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm] <;> simp at this
  one_lt_card := by
    have h01 : Finsupp.single 0 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    have h02 : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    have h12 : Finsupp.single 1 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at this
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    omega
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq :=
    ⟨Finsupp.single 2 1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)), by simp⟩

@[simp]
theorem errataSupportOrder2Linear_k : errataSupportOrder2Linear.k = 2 := by rfl

@[simp]
theorem errataSupportOrder2Linear_monomials :
    errataSupportOrder2Linear.monomials =
      {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} := by
  rfl

/-- Counterexample for `⋂` vs `⋃` on `Y(S)`, `X(S)`, `Y_H(S)`, `X_H(S)` (`GLV.tex:715, 735, 1197,
1239`): for `P = y₀ + y₁ + y₂`, `P ∉ Y_{{0}}`, `P ∉ Z_{{0},0}`, and `P ∉ V(Δ_S)`, so `P` lies
outside every intersection locus; yet `1 + t ∈ Sol(P)` and `1 + t + t^q ∈ Sol₂(P)` for all
`q ≥ 2`, making `Sol₂(P)`, `LSol₂(P)`, and `HSol₂(P)` infinite. -/
theorem errata_intersection_vs_union_init :
    let P : errataSupportOrder2Linear.monomials → ℤ := fun _ ↦ 0
    (P ∉ discInfBendLocus errataSupportOrder2Linear {0}) ∧
    (P ∉ hahnBranchLocus errataSupportOrder2Linear 0 {0}) ∧
    (P ∉ homSingLocus errataSupportOrder2Linear) ∧
    (pairToBoolHahn ℕ {0, 1} ⊤ ∈ natSolSet P) ∧
    (∀ q : ℕ, 2 ≤ q → pairToBoolHahn ℕ {0, 1} (WithTop.some q) ∈ natElemSolSet P) ∧
    (natElemSolSet P).Infinite ∧ (laurentElemSolSet P).Infinite ∧
      (hahnElemSolSet P).Infinite := by
  intro P
  have hk2 : errataSupportOrder2Linear.k = 2 := rfl
  have he0 : Finsupp.single 0 1 ∈ errataSupportOrder2Linear.monomials :=
    Finset.mem_insert_self _ _
  have he1 : Finsupp.single 1 1 ∈ errataSupportOrder2Linear.monomials :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he2 : Finsupp.single 2 1 ∈ errataSupportOrder2Linear.monomials :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hm01 : (⟨Finsupp.single 0 1, he0⟩ : errataSupportOrder2Linear.monomials) ≠
      ⟨Finsupp.single 1 1, he1⟩ := fun h ↦ by
    have := congrArg (fun z : errataSupportOrder2Linear.monomials ↦ z.1 0) h; simp at this
  have hm12 : (⟨Finsupp.single 1 1, he1⟩ : errataSupportOrder2Linear.monomials) ≠
      ⟨Finsupp.single 2 1, he2⟩ := fun h ↦ by
    have := congrArg (fun z : errataSupportOrder2Linear.monomials ↦ z.1 1) h; simp at this
  have hnot_Y0 : P ∉ discInfBendLocus errataSupportOrder2Linear {0} := by
    rw [mem_discInfBendLocus_iff, isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hinf_le : errataSupportOrder2Linear.monomials.attach.inf
        (discEval errataSupportOrder2Linear {0} P ⊤) ≤ ((0 : ℝ) : WithTop ℝ) := by
      have h0 : discEval errataSupportOrder2Linear {0} P ⊤ ⟨Finsupp.single 0 1, he0⟩ =
          ((0 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_top]
        have hsl0 : slopePart (Finsupp.single 0 1) ({0} : Finset ℕ) = 0 := by
          rw [slopePart_def, Finsupp.sum_single_index (by simp)]
          have hne : (({0} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
          simp
        have hc0 : constPart (Finsupp.single 0 1) ({0} : Finset ℕ) = 0 := by
          rw [constPart_def, Finsupp.sum_single_index (by simp)]
          have hne : (({0} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
          simp
        simp [P, hsl0, hc0]
      exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq h0
    have htop_j : ∀ j : ℕ, 1 ≤ j → ∀ hj,
        discEval errataSupportOrder2Linear {0} P ⊤ ⟨Finsupp.single j 1, hj⟩ = ⊤ := by
      intro j hj hj_mem
      rw [discEval_apply, evalAt_top]
      have hsl : slopePart (Finsupp.single j 1) ({0} : Finset ℕ) = 1 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]
        have hne : ¬ (({0} : Finset ℕ).filter (j ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        simp [hne]
      simp [hsl]
    have hcases : ∀ M : errataSupportOrder2Linear.monomials,
        discEval errataSupportOrder2Linear {0} P ⊤ M =
          errataSupportOrder2Linear.monomials.attach.inf
            (discEval errataSupportOrder2Linear {0} P ⊤) →
        M = ⟨Finsupp.single 0 1, he0⟩ := by
      intro M hM
      have hne_top : discEval errataSupportOrder2Linear {0} P ⊤ M ≠ ⊤ := by
        rw [hM]; exact ne_top_of_le_ne_top WithTop.coe_ne_top hinf_le
      have hmem := M.2
      simp only [errataSupportOrder2Linear, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Subtype.ext h
      · exfalso; apply hne_top
        have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
        rw [hEq]; exact htop_j 1 le_rfl he1
      · exfalso; apply hne_top
        have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h
        rw [hEq]; exact htop_j 2 (by omega) he2
    exact hM12 ((hcases M₁ h1).trans (hcases M₂ h2).symm)
  have hnot_Z00 : P ∉ hahnBranchLocus errataSupportOrder2Linear 0 {0} := by
    rw [mem_hahnBranchLocus_iff, hk2]
    have hempty : { lam ∈ hahnInterval 2 0 |
        (P, (lam : WithTop ℝ)) ∈ discBendSet errataSupportOrder2Linear {0} } = ∅ := by
      ext lam; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
      intro hlam hbend
      rw [hahnInterval_def] at hlam
      have h01 : (0 : ℝ) < lam ∧ lam < 1 := by simpa using hlam
      rw [mem_discBendSet_iff, isBendPoint_iff] at hbend
      rcases hbend with ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
      have hev0 : discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ)
          ⟨Finsupp.single 0 1, he0⟩ = ((0 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : (({0} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp [P]
      have hev1 : discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ)
          ⟨Finsupp.single 1 1, he1⟩ = ((lam - 1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (1 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp only [P, Int.cast_zero, WithTop.coe_zero, zero_add, hne, ↓reduceDIte, ↓reduceIte,
          one_mul, Int.cast_neg, Int.cast_one, Nat.cast_one]
        congr 1; ring
      have hev2 : discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ)
          ⟨Finsupp.single 2 1, he2⟩ = ((lam - 2 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp only [P, Int.cast_zero, WithTop.coe_zero, zero_add, hne, ↓reduceDIte, ↓reduceIte,
          one_mul, Int.cast_neg, Nat.cast_one]
        congr 1; ring
      have huniq : ∀ M : errataSupportOrder2Linear.monomials,
          discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ) M =
            errataSupportOrder2Linear.monomials.attach.inf
              (discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ)) →
          M = ⟨Finsupp.single 2 1, he2⟩ := by
        intro M hM
        have hle2 : discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ) M ≤
            discEval errataSupportOrder2Linear {0} P (lam : WithTop ℝ)
              ⟨Finsupp.single 2 1, he2⟩ :=
          hM ▸ Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, he2⟩)
        have hmem := M.2
        simp only [errataSupportOrder2Linear, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exfalso
          have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h
          rw [hEq, hev0, hev2, WithTop.coe_le_coe] at hle2; linarith
        · exfalso
          have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
          rw [hEq, hev1, hev2, WithTop.coe_le_coe] at hle2; linarith
        · exact Subtype.ext h
      exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
    rw [hempty]; simp
  have hnot_hom : P ∉ homSingLocus errataSupportOrder2Linear := by
    rw [mem_homSingLocus_iff, isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hev0 : discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
        Finset.Subset.rfl P ⟨Finsupp.single 0 1, he0⟩ = ((2 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have hev1 : discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
        Finset.Subset.rfl P ⟨Finsupp.single 1 1, he1⟩ = ((1 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have hev2 : discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
        Finset.Subset.rfl P ⟨Finsupp.single 2 1, he2⟩ = ((0 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have huniq : ∀ M : errataSupportOrder2Linear.monomials,
        discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
          Finset.Subset.rfl P M =
          errataSupportOrder2Linear.monomials.attach.inf
            (discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
              Finset.Subset.rfl P) →
        M = ⟨Finsupp.single 2 1, he2⟩ := by
      intro M hM
      have hle2 : discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
          Finset.Subset.rfl P M ≤
          discSliceHom errataSupportOrder2Linear errataSupportOrder2Linear.monomials
            Finset.Subset.rfl P ⟨Finsupp.single 2 1, he2⟩ :=
        hM ▸ Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, he2⟩)
      have hmem := M.2
      simp only [errataSupportOrder2Linear, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exfalso; have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h
        rw [hEq, hev0, hev2, WithTop.coe_le_coe] at hle2; linarith
      · exfalso; have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
        rw [hEq, hev1, hev2, WithTop.coe_le_coe] at hle2; linarith
      · exact Subtype.ext h
    exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hR_sol : pairToBoolHahn ℕ ({0, 1} : Finset ℕ) ⊤ ∈ natSolSet P := by
    have hR : ({0, 1} : Finset ℕ) ∈ nonemptyInitSubsets 2 :=
      mem_nonemptyInitSubsets_iff.mpr ⟨by intro n hn; simp at hn ⊢; omega, ⟨0, by simp⟩⟩
    rw [pairToBoolHahn_top_mem_natSolSet_iff P hR, mem_discInfBendLocus_iff, isBendPoint_iff]
    have hev0 : discEval errataSupportOrder2Linear {0, 1} P ⊤ ⟨Finsupp.single 0 1, he0⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_top]
      have hne : (({0, 1} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
      have hmin : (({0, 1} : Finset ℕ).filter (0 ≤ ·)).min' hne = 0 := by
        apply le_antisymm
        · exact Finset.min'_le _ 0 (by simp)
        · exact Finset.le_min' _ _ _ fun x _ ↦ Nat.zero_le x
      simp [P, slopePart_def, constPart_def]
    have hev1 : discEval errataSupportOrder2Linear {0, 1} P ⊤ ⟨Finsupp.single 1 1, he1⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_top]
      have hne : (({0, 1} : Finset ℕ).filter (1 ≤ ·)).Nonempty := ⟨1, by simp⟩
      have hmin : (({0, 1} : Finset ℕ).filter (1 ≤ ·)).min' hne = 1 := by
        apply le_antisymm
        · exact Finset.min'_le _ 1 (by simp)
        · refine Finset.le_min' _ _ _ fun x hx ↦ ?_; rw [Finset.mem_filter] at hx; exact hx.2
      simp [P, slopePart_def, constPart_def, hne, hmin]
    have hev2 : discEval errataSupportOrder2Linear {0, 1} P ⊤ ⟨Finsupp.single 2 1, he2⟩ = ⊤ := by
      rw [discEval_apply, evalAt_top]
      have hne : ¬ (({0, 1} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
      simp [slopePart_def, hne]
    have hinf : errataSupportOrder2Linear.monomials.attach.inf
        (discEval errataSupportOrder2Linear {0, 1} P ⊤) = ((0 : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq hev0
      · refine Finset.le_inf fun M _ ↦ ?_
        have hmem := M.2
        simp only [errataSupportOrder2Linear, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h; rw [hEq, hev0]
        · have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h; rw [hEq, hev1]
        · have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h; rw [hEq, hev2]; simp
    rw [hinf]
    exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 0 1, he0⟩, Finset.mem_attach _ _,
      ⟨Finsupp.single 1 1, he1⟩, Finset.mem_attach _ _, hm01, hev0, hev1⟩
  have hq_sol : ∀ q : ℕ, 2 ≤ q →
      pairToBoolHahn ℕ {0, 1} (WithTop.some q) ∈ natElemSolSet P := by
    intro q hq
    have hRk : ({0, 1} : Finset ℕ) ⊆ Finset.range 2 := fun n hn ↦ by simp at hn ⊢; omega
    have hq_cast : ((Nat.castAddMonoidHom ℝ q : ℝ) : WithTop ℝ) = ((q : ℝ) : WithTop ℝ) := rfl
    rw [pairToBoolHahn_coe_mem_natElemSolSet_iff P hRk hq, mem_discBendSet_iff]
    change IsBendPoint errataSupportOrder2Linear.monomials.attach
      (discEval errataSupportOrder2Linear {0, 1} P ((Nat.castAddMonoidHom ℝ q : ℝ) : WithTop ℝ))
    rw [hq_cast]
    have hev0 : discEval errataSupportOrder2Linear {0, 1} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 0 1, he0⟩ = ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hne : (({0, 1} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
      have hmin : (({0, 1} : Finset ℕ).filter (0 ≤ ·)).min' hne = 0 :=
        le_antisymm (Finset.min'_le _ 0 (by simp)) (Finset.le_min' _ _ _ fun x _ ↦ Nat.zero_le x)
      simp [P, constPart_def, slopePart_def]
    have hev1 : discEval errataSupportOrder2Linear {0, 1} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 1 1, he1⟩ = ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hne : (({0, 1} : Finset ℕ).filter (1 ≤ ·)).Nonempty := ⟨1, by simp⟩
      have hmin : (({0, 1} : Finset ℕ).filter (1 ≤ ·)).min' hne = 1 := by
        apply le_antisymm (Finset.min'_le _ 1 (by simp))
        refine Finset.le_min' _ _ _ fun x hx ↦ ?_; rw [Finset.mem_filter] at hx; exact hx.2
      simp [P, constPart_def, slopePart_def, hne, hmin]
    have hev2 : discEval errataSupportOrder2Linear {0, 1} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 2 1, he2⟩ = (((q : ℝ) - 2 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hne : ¬ (({0, 1} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
      rw [constPart_def, Finsupp.sum_single_index (by simp),
        slopePart_def, Finsupp.sum_single_index (by simp)]
      simp only [P, Int.cast_zero, WithTop.coe_zero, zero_add, hne, ↓reduceDIte, ↓reduceIte,
        one_mul, Int.cast_neg, Nat.cast_one]
      congr 1; ring
    have hinf : errataSupportOrder2Linear.monomials.attach.inf
        (discEval errataSupportOrder2Linear {0, 1} P ((q : ℝ) : WithTop ℝ)) =
        ((0 : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq hev0
      · refine Finset.le_inf fun M _ ↦ ?_
        have hmem := M.2
        simp only [errataSupportOrder2Linear, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h; rw [hEq, hev0]
        · have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h; rw [hEq, hev1]
        · have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h
          rw [hEq, hev2, WithTop.coe_le_coe]
          have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
    rw [isBendPoint_iff, hinf]
    exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 0 1, he0⟩, Finset.mem_attach _ _,
      ⟨Finsupp.single 1 1, he1⟩, Finset.mem_attach _ _, hm01, hev0, hev1⟩
  have hnat_inf : (natElemSolSet P).Infinite := by
    let f : ℕ → HahnSeries ℕ BoolSemifield := fun q ↦ pairToBoolHahn ℕ {0, 1} (WithTop.some q)
    have hsub : f '' Set.Ici 2 ⊆ natElemSolSet P := by
      rintro _ ⟨q, hq, rfl⟩; exact hq_sol q hq
    have hinj : Set.InjOn f (Set.Ici 2) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have hq1_ge : 2 ≤ q₁ := hq₁
      have hsup := congrArg HahnSeries.support hEq
      rw [support_pairToBoolHahn_coe, support_pairToBoolHahn_coe] at hsup
      have hmem : q₁ ∈ insert q₂ ((fun n : ℕ ↦ n • (1 : ℕ)) '' ({0, 1} : Finset ℕ)) := by
        rw [← hsup]; exact Or.inl rfl
      rcases hmem with h | ⟨n, hn, hnEq⟩
      · exact h
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, nsmul_eq_mul,
          mul_one] at hn hnEq
        rcases hn with rfl | rfl <;> omega
    exact ((Set.Ici_infinite 2).image hinj).mono hsub
  have hlaur_inf : (laurentElemSolSet P).Infinite := by
    have hsub : natToIntBool '' natElemSolSet P ⊆ laurentElemSolSet P := by
      rintro _ ⟨φ, hφ, rfl⟩; exact (natToIntBool_mem_laurentElemSolSet_iff P φ).mpr hφ
    exact (hnat_inf.image natToIntBool_injective.injOn).mono hsub
  have hhahn_inf : (hahnElemSolSet P).Infinite := by
    have hsub : intToRealBool '' laurentElemSolSet P ⊆ hahnElemSolSet P := by
      rintro _ ⟨φ, hφ, rfl⟩; exact (intToRealBool_mem_hahnElemSolSet_iff P φ).mpr hφ
    exact (hlaur_inf.image intToRealBool_injective.injOn).mono hsub
  exact ⟨hnot_Y0, hnot_Z00, hnot_hom, hR_sol, hq_sol, hnat_inf, hlaur_inf, hhahn_inf⟩

end InitIntersectionCounterexample

end Papers.arxiv_2606_21829
