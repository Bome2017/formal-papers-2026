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

public import Papers.arxiv_2606_21829.Discriminants

/-!
# Solutions in `[k - 1]`, Regularity Criterion, and Cardinality Bounds

This module formalizes §4.1–§4.2 of the paper (`GLV.tex:692-842`): nonempty initial subsets
`R ⊆ [k - 1]`, the discriminant bend locus at `∞` (`discInfBendLocus` `Y_R` and repaired
`singInitLocus` `Y(S)`), asymptotic initial-segment loci (`asympInitDiscLocus` `Y_R^{asymp}` and
repaired `rem:prop:ud`), repaired regularity (`regSingLocus` `X(S)` and `SupportSet.IsRegular`),
the finiteness characterization `thm:crit_fin`, `coro:coro1`, the repaired monomial cardinality
bound on minimal solutions (`Prop L822`), the linear specialization (`Ex L831`), and
`eq:difference_between_k_and_min`.

## Main declarations

- `nonemptyInitSubsets`, `discInfBendLocus`, `singInitLocus`
- `pairToBoolHahn_top_mem_natSolSet_iff`, `no_init_natSol_iff_notMem_singInitLocus`
- `minSlope`, `minSlopeSlice`, `asympInitDiscLocus`, `asympInitSingLocus`
- `mem_asympInitDiscLocus_iff_eventually_sol`, `singInitLocus_subset_asympInitSingLocus`
- `regSingLocus`, `SupportSet.IsRegular`, `finite_natElemSolSet_iff_isRegular`
- `isRegular_iff_minSolSet_structure`, `card_support_natMinSolSetInit_le`,
  `natElemSolSet_sdiff_minSolSet`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Initial-segment solutions `R ⊆ [k - 1]` and `Y(S)` -/

section InitSegmentSolutions

/-- Nonempty subsets `∅ ≠ R ⊆ [k - 1]` (`GLV.tex:709-715`). -/
def nonemptyInitSubsets (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter Finset.Nonempty

theorem nonemptyInitSubsets_def (k : ℕ) :
    nonemptyInitSubsets k = (Finset.range k).powerset.filter Finset.Nonempty := by
  rfl

@[simp]
theorem mem_nonemptyInitSubsets_iff {k : ℕ} {R : Finset ℕ} :
    R ∈ nonemptyInitSubsets k ↔ R ⊆ Finset.range k ∧ R.Nonempty := by
  simp [nonemptyInitSubsets_def]

/-- Locus `Y_R = V(Δ_{S,R}|_{z = ∞}) ∩ ℤ_S` (`GLV.tex:712`). -/
noncomputable def discInfBendLocus (S : SupportSet) (R : Finset ℕ) : Set (S.monomials → ℤ) :=
  { P | IsBendPoint S.monomials.attach (discEval S R P ⊤) }

@[simp]
theorem mem_discInfBendLocus_iff {S : SupportSet} {R : Finset ℕ} {P : S.monomials → ℤ} :
    P ∈ discInfBendLocus S R ↔ IsBendPoint S.monomials.attach (discEval S R P ⊤) :=
  Iff.rfl

/-- Repaired locus `Y(S) = ⋃_{∅ ≠ R ⊆ [k - 1]} Y_R` (replacing `⋂` at `GLV.tex:715`). -/
noncomputable def singInitLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  ⋃ R ∈ nonemptyInitSubsets S.k, discInfBendLocus S R

@[simp]
theorem mem_singInitLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ singInitLocus S ↔ ∃ R ∈ nonemptyInitSubsets S.k, P ∈ discInfBendLocus S R := by
  simp only [singInitLocus, Set.mem_iUnion, exists_prop]

/-- Characterization of pure initial solutions `R ∈ Sol(P)` (`GLV.tex:719-724`). -/
theorem pairToBoolHahn_top_mem_natSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    {R : Finset ℕ} (hR : R ∈ nonemptyInitSubsets S.k) :
    pairToBoolHahn ℕ R ⊤ ∈ natSolSet P ↔ P ∈ discInfBendLocus S R := by
  obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR
  have hpi : piK S.k (pairToBoolHahn ℕ R ⊤) = pairToBoolHahn ℕ R ⊤ :=
    piK_pairToBoolHahn_top hRk
  have h0 : pairToBoolHahn ℕ R ⊤ ≠ 0 := by
    intro h0
    have hsup := congrArg HahnSeries.support h0
    rw [support_pairToBoolHahn_top, support_zero] at hsup
    obtain ⟨n, hn⟩ := hRne
    have : n ∈ (∅ : Set ℕ) := hsup ▸ ⟨n, hn, by simp⟩
    exact this
  have hmem_iff : pairToBoolHahn ℕ R ⊤ ∈ natElemSolSet P ↔
      pairToBoolHahn ℕ R ⊤ ∈ natSolSet P := by
    rw [mem_natElemSolSet_iff, and_iff_left hpi]
  rw [← hmem_iff, mem_natElemSolSet_iff_discBendSet hpi h0,
    initFinset_pairToBoolHahn_top Nat.one_pos hRk, tailSeries_pairToBoolHahn_top hRk,
    orderTop_zero, WithTop.map_top, mem_discBendSet_iff, mem_discInfBendLocus_iff]

/-- Pair `(R, q)` with `R ⊆ [k - 1]` and `S.k ≤ q` evaluates as an elementary `k`-solution iff
`(P, q) ∈ V(Δ_{S,R})` (`prop:discs`, `GLV.tex:702, 803`). -/
theorem pairToBoolHahn_coe_mem_natElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    {R : Finset ℕ} (hRk : R ⊆ Finset.range S.k) {q : ℕ} (hq : S.k ≤ q) :
    pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P ↔
      (P, ((q : ℝ) : WithTop ℝ)) ∈ discBendSet S R := by
  have hni : ¬ IsInitNat ℕ S.k q := by rw [isInitNat_nat]; exact Nat.not_lt.mpr hq
  have hlt : ∀ n ∈ R, n • (1 : ℕ) < q := fun n hn ↦ by
    simp only [nsmul_eq_mul, mul_one]
    exact (Finset.mem_range.mp (hRk hn)).trans_le hq
  have hpi : piK S.k (pairToBoolHahn ℕ R (WithTop.some q)) =
      pairToBoolHahn ℕ R (WithTop.some q) :=
    piK_pairToBoolHahn_coe hRk hni hlt
  have h0 : pairToBoolHahn ℕ R (WithTop.some q) ≠ 0 := by
    intro h0
    have hsup := congrArg HahnSeries.support h0
    rw [support_pairToBoolHahn_coe, support_zero] at hsup
    exact (Set.insert_nonempty _ _).ne_empty hsup
  rw [mem_natElemSolSet_iff_discBendSet hpi h0,
    initFinset_pairToBoolHahn_coe Nat.one_pos hRk hni,
    orderTop_tailSeries_pairToBoolHahn_coe hRk hni, WithTop.map_coe]
  rfl

/-- Characterization of having no tropical solution supported inside `[k - 1]` (`GLV.tex:719-724`,
using repaired `Y(S)`). -/
theorem no_init_natSol_iff_notMem_singInitLocus {S : SupportSet} (P : S.monomials → ℤ) :
    (∀ φ ∈ natSolSet P, ¬ (φ.support ⊆ Set.Iio S.k)) ↔ P ∉ singInitLocus S := by
  constructor
  · intro hnone hsing
    obtain ⟨R, hR, hPR⟩ := mem_singInitLocus_iff.mp hsing
    have hsol := (pairToBoolHahn_top_mem_natSolSet_iff P hR).mpr hPR
    apply hnone _ hsol
    rw [support_pairToBoolHahn_top]
    rintro _ ⟨n, hn, rfl⟩
    simpa using Finset.mem_range.mp ((mem_nonemptyInitSubsets_iff.mp hR).1 hn)
  · intro hnot φ hφ hsub
    have h0 : φ ≠ 0 := fun h ↦ zero_notMem_tropSolSet _ P (h ▸ mem_natSolSet_iff.mp hφ)
    set R := initFinset S.k φ
    have hRk : R ⊆ Finset.range S.k := fun n hn ↦ Finset.mem_range.mpr (mem_initFinset_iff.mp hn).1
    have hRne : R.Nonempty := by
      obtain ⟨n, hn⟩ := support_nonempty_iff.mpr h0
      exact ⟨n, mem_initFinset_iff.mpr ⟨hsub hn, by simpa using hn⟩⟩
    have hR : R ∈ nonemptyInitSubsets S.k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
    have hEq : pairToBoolHahn ℕ R ⊤ = φ := by
      apply boolHahn_ext_of_support
      rw [support_pairToBoolHahn_top]
      ext n; simp only [Set.mem_image, Finset.mem_coe, smul_eq_mul, mul_one]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' := (mem_initFinset_iff.mp hm).2
        simp only [nsmul_eq_mul, mul_one] at hm'
        exact hm'
      · intro hn
        exact ⟨n, mem_initFinset_iff.mpr ⟨hsub hn, by simpa [nsmul_eq_mul, mul_one] using hn⟩, rfl⟩
    exact hnot (mem_singInitLocus_iff.mpr ⟨R, hR,
      (pairToBoolHahn_top_mem_natSolSet_iff P hR).mp (hEq ▸ hφ)⟩)

end InitSegmentSolutions

/-! ### 2. Asymptotic initial discriminant `Y_R^{asymp}`, regularity, and `thm:crit_fin` -/

section AsymptoticAndRegularity

/-- Minimal slope `min_{M ∈ S} d(M, R)` of `|M|_R(z)` across `S`. -/
def minSlope (S : SupportSet) (R : Finset ℕ) : ℕ :=
  S.monomials.attach.inf' (Finset.attach_nonempty_iff.mpr S.nonempty)
    fun M ↦ slopePart M.1 R

theorem minSlope_def (S : SupportSet) (R : Finset ℕ) :
    minSlope S R = S.monomials.attach.inf' (Finset.attach_nonempty_iff.mpr S.nonempty)
      fun M ↦ slopePart M.1 R := by
  rfl

theorem minSlope_le_slopePart {S : SupportSet} {R : Finset ℕ} {M : ℕ →₀ ℕ}
    (hM : M ∈ S.monomials) : minSlope S R ≤ slopePart M R := by
  rw [minSlope_def]
  exact Finset.inf'_le (fun M : S.monomials ↦ slopePart M.1 R) (Finset.mem_attach _ ⟨M, hM⟩)

theorem exists_eq_minSlope (S : SupportSet) (R : Finset ℕ) :
    ∃ M ∈ S.monomials, slopePart M R = minSlope S R := by
  rw [minSlope_def]
  obtain ⟨M, _, hm⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr S.nonempty) (fun M : S.monomials ↦ slopePart M.1 R)
  exact ⟨M.1, M.2, hm.symm⟩

/-- Monomials in `S` attaining minimal slope `d(M, R) = minSlope S R`. -/
def minSlopeSlice (S : SupportSet) (R : Finset ℕ) : Finset (ℕ →₀ ℕ) :=
  S.monomials.filter fun M ↦ slopePart M R = minSlope S R

theorem minSlopeSlice_def (S : SupportSet) (R : Finset ℕ) :
    minSlopeSlice S R = S.monomials.filter fun M ↦ slopePart M R = minSlope S R := by
  rfl

theorem minSlopeSlice_subset (S : SupportSet) (R : Finset ℕ) :
    minSlopeSlice S R ⊆ S.monomials :=
  Finset.filter_subset _ _

@[simp]
theorem mem_minSlopeSlice_iff {S : SupportSet} {R : Finset ℕ} {M : ℕ →₀ ℕ} :
    M ∈ minSlopeSlice S R ↔ M ∈ S.monomials ∧ slopePart M R = minSlope S R := by
  rw [minSlopeSlice_def, Finset.mem_filter]

/-- Asymptotic initial discriminant locus `Y_R^{asymp}`: parameters `P` for which
`a_M + c(M, R)` attains a bend point across `minSlopeSlice S R`. -/
noncomputable def asympInitDiscLocus (S : SupportSet) (R : Finset ℕ) :
    Set (S.monomials → ℤ) :=
  { P | IsBendPoint (minSlopeSlice S R).attach fun M ↦
      ((P ⟨M.1, minSlopeSlice_subset S R M.2⟩ + constPart M.1 R : ℝ) : WithTop ℝ) }

@[simp]
theorem mem_asympInitDiscLocus_iff {S : SupportSet} {R : Finset ℕ} {P : S.monomials → ℤ} :
    P ∈ asympInitDiscLocus S R ↔
      IsBendPoint (minSlopeSlice S R).attach fun M ↦
        ((P ⟨M.1, minSlopeSlice_subset S R M.2⟩ + constPart M.1 R : ℝ) : WithTop ℝ) :=
  Iff.rfl

private lemma discEval_coe_eq (S : SupportSet) (R : Finset ℕ) (P : S.monomials → ℤ)
    (q : ℕ) (M : S.monomials) :
    discEval S R P ((q : ℝ) : WithTop ℝ) M =
      ((((P M + constPart M.1 R : ℤ) + (slopePart M.1 R : ℤ) * (q : ℤ) : ℤ) : ℝ) :
        WithTop ℝ) := by
  rw [discEval_apply, evalAt_coe, ← WithTop.coe_add]
  congr 1; push_cast; ring

/-- Repaired `rem:prop:ud`: for `R ⊆ [k - 1]`, `P ∈ Y_R^{asymp}` iff `R ∪ {q} ∈ Sol_k(P)` for all
sufficiently large `q`, and iff `{q ≥ k | R ∪ {q} ∈ Sol_k(P)}` is infinite. -/
theorem mem_asympInitDiscLocus_iff_eventually_sol {S : SupportSet} (P : S.monomials → ℤ)
    {R : Finset ℕ} (hRk : R ⊆ Finset.range S.k) :
    (P ∈ asympInitDiscLocus S R ↔
      { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P }.Infinite) ∧
    (P ∈ asympInitDiscLocus S R ↔
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P) := by
  let c : S.monomials → ℤ := fun M ↦ P M + constPart M.1 R
  let B : ℕ := max S.k (2 * (S.monomials.attach.sup fun M ↦ Int.natAbs (c M)) + 1)
  have hBk : S.k ≤ B := le_max_left _ _
  have hc_bd : ∀ M₁ M₂ : S.monomials, c M₁ - c M₂ < (B : ℤ) := by
    intro M₁ M₂
    have h1 : Int.natAbs (c M₁) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₁)
    have h2 : Int.natAbs (c M₂) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₂)
    have hB2 : 2 * (S.monomials.attach.sup fun M ↦ Int.natAbs (c M)) + 1 ≤ B := le_max_right _ _
    omega
  have hslope_lt : ∀ {M₀ M : S.monomials}, M₀.1 ∈ minSlopeSlice S R → M.1 ∉ minSlopeSlice S R →
      ∀ q : ℕ, B ≤ q →
        discEval S R P ((q : ℝ) : WithTop ℝ) M₀ < discEval S R P ((q : ℝ) : WithTop ℝ) M := by
    intro M₀ M hM₀ hM q hq
    rw [discEval_coe_eq, discEval_coe_eq, WithTop.coe_lt_coe, Int.cast_lt]
    have hd₀ : slopePart M₀.1 R = minSlope S R := (mem_minSlopeSlice_iff.mp hM₀).2
    have hle : minSlope S R ≤ slopePart M.1 R := minSlope_le_slopePart M.2
    have hne : slopePart M.1 R ≠ minSlope S R := fun h ↦ hM (mem_minSlopeSlice_iff.mpr ⟨M.2, h⟩)
    have hmul : (B : ℤ) ≤ ((slopePart M.1 R : ℤ) - (slopePart M₀.1 R : ℤ)) * (q : ℤ) := by
      have h1 : (1 : ℤ) ≤ (slopePart M.1 R : ℤ) - (slopePart M₀.1 R : ℤ) := by omega
      calc (B : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq
        _ = 1 * (q : ℤ) := (one_mul _).symm
        _ ≤ ((slopePart M.1 R : ℤ) - (slopePart M₀.1 R : ℤ)) * (q : ℤ) := by gcongr
    have hcm := hc_bd M₀ M
    change c M₀ + (slopePart M₀.1 R : ℤ) * (q : ℤ) < c M + (slopePart M.1 R : ℤ) * (q : ℤ)
    nlinarith
  have hbend_eq : ∀ {q : ℕ}, B ≤ q →
      (IsBendPoint S.monomials.attach (discEval S R P ((q : ℝ) : WithTop ℝ)) ↔
        P ∈ asympInitDiscLocus S R) := by
    intro q hq
    obtain ⟨M₀, hM₀, hs₀⟩ := exists_eq_minSlope S R
    have hM₀_slice : M₀ ∈ minSlopeSlice S R := mem_minSlopeSlice_iff.mpr ⟨hM₀, hs₀⟩
    let sliceVal : minSlopeSlice S R → WithTop ℝ := fun M ↦
      ((P ⟨M.1, minSlopeSlice_subset S R M.2⟩ + constPart M.1 R : ℝ) : WithTop ℝ)
    let shift : WithTop ℝ := (((minSlope S R : ℝ) * (q : ℝ) : ℝ) : WithTop ℝ)
    have hslice_eq : ∀ M : minSlopeSlice S R,
        discEval S R P ((q : ℝ) : WithTop ℝ) ⟨M.1, minSlopeSlice_subset S R M.2⟩ =
          sliceVal M + shift := by
      intro M
      rw [discEval_coe_eq, (mem_minSlopeSlice_iff.mp M.2).2, ← WithTop.coe_add]
      congr 1; dsimp only [sliceVal, shift]; push_cast; ring
    have hnot_att : ∀ M : S.monomials, M.1 ∉ minSlopeSlice S R →
        discEval S R P ((q : ℝ) : WithTop ℝ) M ≠
          S.monomials.attach.inf (discEval S R P ((q : ℝ) : WithTop ℝ)) := by
      intro M hM heq
      have hle : S.monomials.attach.inf (discEval S R P ((q : ℝ) : WithTop ℝ)) ≤
          discEval S R P ((q : ℝ) : WithTop ℝ) ⟨M₀, hM₀⟩ :=
        Finset.inf_le (Finset.mem_attach _ ⟨M₀, hM₀⟩)
      exact (hslope_lt hM₀_slice hM q hq).not_ge (heq ▸ hle)
    have hinf_eq : S.monomials.attach.inf (discEval S R P ((q : ℝ) : WithTop ℝ)) =
        (minSlopeSlice S R).attach.inf sliceVal + shift := by
      have hle1 : S.monomials.attach.inf (discEval S R P ((q : ℝ) : WithTop ℝ)) ≤
          (minSlopeSlice S R).attach.inf sliceVal + shift := by
        rw [← finset_inf_add_right (minSlopeSlice S R).attach sliceVal shift,
          Finset.inf_congr rfl fun M _ ↦ (hslice_eq M).symm]
        exact Finset.le_inf fun M _ ↦ Finset.inf_le (Finset.mem_attach _ _)
      have hle2 : (minSlopeSlice S R).attach.inf sliceVal + shift ≤
          S.monomials.attach.inf (discEval S R P ((q : ℝ) : WithTop ℝ)) := by
        refine Finset.le_inf fun M _ ↦ ?_
        by_cases hMs : M.1 ∈ minSlopeSlice S R
        · have hMeq : M = ⟨M.1, minSlopeSlice_subset S R hMs⟩ := rfl
          rw [hMeq, hslice_eq ⟨M.1, hMs⟩]
          exact add_le_add (Finset.inf_le (Finset.mem_attach _ ⟨M.1, hMs⟩)) le_rfl
        · have hadd : (minSlopeSlice S R).attach.inf sliceVal + shift ≤
              discEval S R P ((q : ℝ) : WithTop ℝ) ⟨M₀, hM₀⟩ := by
            rw [hslice_eq ⟨M₀, hM₀_slice⟩]
            exact add_le_add (Finset.inf_le (Finset.mem_attach _ ⟨M₀, hM₀_slice⟩)) le_rfl
          exact hadd.trans (hslope_lt hM₀_slice hMs q hq).le
      exact le_antisymm hle1 hle2
    simp only [mem_asympInitDiscLocus_iff, isBendPoint_iff, hinf_eq]
    have hne_iff :
        (minSlopeSlice S R).attach.inf sliceVal + shift ≠ ⊤ ↔
          (minSlopeSlice S R).attach.inf sliceVal ≠ ⊤ := by
      rw [ne_eq, WithTop.add_eq_top, not_or]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_ne_top⟩⟩
    rw [hne_iff]
    constructor <;> rintro ⟨hne, x, _, y, _, hxy, hfx, hfy⟩
    · have hx_s : x.1 ∈ minSlopeSlice S R := by
        by_contra hnx; exact hnot_att x hnx (hfx.trans hinf_eq.symm)
      have hy_s : y.1 ∈ minSlopeSlice S R := by
        by_contra hny; exact hnot_att y hny (hfy.trans hinf_eq.symm)
      refine ⟨hne, ⟨x.1, hx_s⟩, Finset.mem_attach _ _, ⟨y.1, hy_s⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : minSlopeSlice S R ↦ z.1) hEq)), ?_, ?_⟩
      · have hxEq : x = ⟨x.1, minSlopeSlice_subset S R hx_s⟩ := rfl
        rw [hxEq, hslice_eq ⟨x.1, hx_s⟩] at hfx
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfx
      · have hyEq : y = ⟨y.1, minSlopeSlice_subset S R hy_s⟩ := rfl
        rw [hyEq, hslice_eq ⟨y.1, hy_s⟩] at hfy
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfy
    · refine ⟨hne, ⟨x.1, minSlopeSlice_subset S R x.2⟩, Finset.mem_attach _ _,
        ⟨y.1, minSlopeSlice_subset S R y.2⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : S.monomials ↦ z.1) hEq)), ?_, ?_⟩
      · rw [hslice_eq x]; exact congrArg (· + shift) hfx
      · rw [hslice_eq y]; exact congrArg (· + shift) hfy
  have hsol_eq : ∀ {q : ℕ}, B ≤ q →
      (pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P ↔
        P ∈ asympInitDiscLocus S R) := by
    intro q hq
    rw [pairToBoolHahn_coe_mem_natElemSolSet_iff P hRk (hBk.trans hq), mem_discBendSet_iff]
    exact hbend_eq hq
  constructor
  · constructor
    · intro hP
      exact (Set.Ici_infinite B).mono fun q hq ↦ ⟨hBk.trans hq, (hsol_eq hq).mpr hP⟩
    · intro hinf
      obtain ⟨q, hq, hq_ge⟩ := (hinf.sdiff (Set.finite_lt_nat B)).nonempty
      exact (hsol_eq (not_lt.mp hq_ge)).mp hq.2
  · constructor
    · intro hP
      exact ⟨B, fun q hq ↦ (hsol_eq hq).mpr hP⟩
    · rintro ⟨Q, hQ⟩
      exact (hsol_eq (le_max_left B Q)).mp (hQ (max B Q) (le_max_right B Q))

/-- Asymptotic initial singularity locus `Y_asymp(S) = ⋃_{∅ ≠ R ⊆ [k - 1]} Y_R^{asymp}`. -/
noncomputable def asympInitSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  ⋃ R ∈ nonemptyInitSubsets S.k, asympInitDiscLocus S R

@[simp]
theorem mem_asympInitSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ asympInitSingLocus S ↔ ∃ R ∈ nonemptyInitSubsets S.k, P ∈ asympInitDiscLocus S R := by
  simp only [asympInitSingLocus, Set.mem_iUnion, exists_prop]

/-- Inclusion `Y_R ⊆ Y_R^{asymp}` (when `P ∈ Y_R`, necessarily `minSlope S R = 0`). -/
theorem discInfBendLocus_subset_asympInitDiscLocus (S : SupportSet) (R : Finset ℕ) :
    discInfBendLocus S R ⊆ asympInitDiscLocus S R := by
  intro P hP
  rw [mem_discInfBendLocus_iff, isBendPoint_iff] at hP
  rcases hP with ⟨hne_top, M₁, _, M₂, _, hM12, hfm₁, hfm₂⟩
  have hzero : minSlope S R = 0 := by
    have hnt₁ : discEval S R P ⊤ M₁ ≠ ⊤ := hfm₁.symm ▸ hne_top
    rw [discEval_apply, evalAt_top] at hnt₁
    by_cases hs : slopePart M₁.1 R = 0
    · exact Nat.eq_zero_of_le_zero (hs ▸ minSlope_le_slopePart M₁.2)
    · exfalso; simp only [hs, ↓reduceIte, WithTop.add_top] at hnt₁; exact hnt₁ rfl
  let sliceVal : minSlopeSlice S R → WithTop ℝ := fun M ↦
    ((P ⟨M.1, minSlopeSlice_subset S R M.2⟩ + constPart M.1 R : ℝ) : WithTop ℝ)
  have hval_slice : ∀ M : minSlopeSlice S R,
      discEval S R P ⊤ ⟨M.1, minSlopeSlice_subset S R M.2⟩ = sliceVal M := fun M ↦ by
    have hs0 : slopePart M.1 R = 0 := (mem_minSlopeSlice_iff.mp M.2).2.trans hzero
    rw [discEval_apply, evalAt_top]
    simp only [hs0, ↓reduceIte, ← WithTop.coe_add]
    congr 1
  have hM₁_s : M₁.1 ∈ minSlopeSlice S R := by
    refine mem_minSlopeSlice_iff.mpr ⟨M₁.2, ?_⟩
    have hnt : discEval S R P ⊤ M₁ ≠ ⊤ := hfm₁.symm ▸ hne_top
    rw [discEval_apply, evalAt_top] at hnt
    by_cases hs : slopePart M₁.1 R = 0
    · exact hs.trans hzero.symm
    · exfalso; simp only [hs, ↓reduceIte, WithTop.add_top] at hnt; exact hnt rfl
  have hM₂_s : M₂.1 ∈ minSlopeSlice S R := by
    refine mem_minSlopeSlice_iff.mpr ⟨M₂.2, ?_⟩
    have hnt : discEval S R P ⊤ M₂ ≠ ⊤ := hfm₂.symm ▸ hne_top
    rw [discEval_apply, evalAt_top] at hnt
    by_cases hs : slopePart M₂.1 R = 0
    · exact hs.trans hzero.symm
    · exfalso; simp only [hs, ↓reduceIte, WithTop.add_top] at hnt; exact hnt rfl
  have hinf_eq :
      S.monomials.attach.inf (discEval S R P ⊤) = (minSlopeSlice S R).attach.inf sliceVal := by
    apply le_antisymm
    · refine Finset.le_inf fun M _ ↦ ?_
      rw [← hval_slice M]
      exact Finset.inf_le (Finset.mem_attach _ ⟨M.1, minSlopeSlice_subset S R M.2⟩)
    · refine Finset.le_inf fun M _ ↦ ?_
      by_cases hs : slopePart M.1 R = 0
      · have hMs : M.1 ∈ minSlopeSlice S R := mem_minSlopeSlice_iff.mpr ⟨M.2, hs.trans hzero.symm⟩
        have hMeq : M = ⟨M.1, minSlopeSlice_subset S R hMs⟩ := rfl
        rw [hMeq, hval_slice ⟨M.1, hMs⟩]
        exact Finset.inf_le (Finset.mem_attach _ ⟨M.1, hMs⟩)
      · rw [discEval_apply, evalAt_top]
        simp only [hs, ↓reduceIte, WithTop.add_top, le_top]
  rw [mem_asympInitDiscLocus_iff, isBendPoint_iff]
  refine ⟨hinf_eq ▸ hne_top, ⟨M₁.1, hM₁_s⟩, Finset.mem_attach _ _, ⟨M₂.1, hM₂_s⟩,
    Finset.mem_attach _ _,
    fun hEq ↦ hM12 (Subtype.ext (congrArg (fun z : minSlopeSlice S R ↦ z.1) hEq)), ?_, ?_⟩
  · have hEq₁ : M₁ = ⟨M₁.1, minSlopeSlice_subset S R hM₁_s⟩ := rfl
    change sliceVal ⟨M₁.1, hM₁_s⟩ = (minSlopeSlice S R).attach.inf sliceVal
    rw [← hval_slice ⟨M₁.1, hM₁_s⟩, ← hEq₁, ← hinf_eq]; exact hfm₁
  · have hEq₂ : M₂ = ⟨M₂.1, minSlopeSlice_subset S R hM₂_s⟩ := rfl
    change sliceVal ⟨M₂.1, hM₂_s⟩ = (minSlopeSlice S R).attach.inf sliceVal
    rw [← hval_slice ⟨M₂.1, hM₂_s⟩, ← hEq₂, ← hinf_eq]; exact hfm₂

theorem singInitLocus_subset_asympInitSingLocus (S : SupportSet) :
    singInitLocus S ⊆ asympInitSingLocus S := fun _ h ↦ by
  obtain ⟨R, hR, hPR⟩ := mem_singInitLocus_iff.mp h
  exact mem_asympInitSingLocus_iff.mpr ⟨R, hR, discInfBendLocus_subset_asympInitDiscLocus S R hPR⟩

/-- Repaired regularity locus `X(S) = Y_asymp(S) ∪ V(Δ_{S_min})` (union replacing `⋂` at
`GLV.tex:735` and `Y_asymp(S)` replacing `Y(S)` to account for positive `minSlope S R`). -/
noncomputable def regSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  asympInitSingLocus S ∪ minDegSingLocus S

@[simp]
theorem mem_regSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ regSingLocus S ↔ P ∈ asympInitSingLocus S ∨ P ∈ minDegSingLocus S :=
  Iff.rfl

/-- Regular `OTDE` (`def:ext_regular`, repaired): `P ∉ X(S)`. -/
def SupportSet.IsRegular {S : SupportSet} (P : S.monomials → ℤ) : Prop :=
  P ∉ regSingLocus S

theorem SupportSet.isRegular_iff {S : SupportSet} {P : S.monomials → ℤ} :
    SupportSet.IsRegular P ↔ P ∉ regSingLocus S :=
  Iff.rfl

/-- Decomposition of `Sol_k(P, [k - 1])` into finite pure initial solutions and tail pairs. -/
private lemma natElemSolSet_init_eq {S : SupportSet} (P : S.monomials → ℤ) :
    elemInitPart ℕ S.k (natElemSolSet P) =
      ((nonemptyInitSubsets S.k : Set (Finset ℕ)).image fun R ↦ pairToBoolHahn ℕ R ⊤) ∩
        natElemSolSet P ∪
      ⋃ R ∈ nonemptyInitSubsets S.k,
        (fun q : ℕ ↦ pairToBoolHahn ℕ R (WithTop.some q)) ''
          { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P } := by
  ext φ
  rw [mem_elemInitPart_iff_ne_zero]
  constructor
  · rintro ⟨hφ, h0, hinit⟩
    have hpi : piK S.k φ = φ := (mem_natElemSolSet_iff.mp hφ).2
    have hord_lt : φ.order < S.k := isInitNat_nat.mp hinit
    have hord_mem : φ.order ∈ φ.support :=
      (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
    set R := initFinset S.k φ
    have hRk : R ⊆ Finset.range S.k := fun n hn ↦ Finset.mem_range.mpr (mem_initFinset_iff.mp hn).1
    have hRne : R.Nonempty := ⟨φ.order, mem_initFinset_iff.mpr ⟨hord_lt, by simpa using hord_mem⟩⟩
    have hR : R ∈ nonemptyInitSubsets S.k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
    by_cases ht : tailSeries S.k φ = 0
    · left
      have hEq : pairToBoolHahn ℕ R ⊤ = φ := by
        apply boolHahn_ext_of_support
        rw [support_pairToBoolHahn_top]
        ext n; simp only [Set.mem_image, Finset.mem_coe, smul_eq_mul, mul_one]
        constructor
        · rintro ⟨m, hm, rfl⟩
          have hm' := (mem_initFinset_iff.mp hm).2
          simp only [nsmul_eq_mul, mul_one] at hm'
          exact hm'
        · intro hn
          have hnk : n < S.k := by
            by_contra hge
            have hm_t : n ∈ (tailSeries S.k φ).support := by
              rw [support_tailSeries]; exact ⟨hn, by rw [isInitNat_nat]; exact hge⟩
            rw [ht, support_zero] at hm_t; exact hm_t
          exact ⟨n, mem_initFinset_iff.mpr ⟨hnk, by simpa [nsmul_eq_mul, mul_one] using hn⟩, rfl⟩
      exact ⟨⟨R, hR, hEq⟩, hφ⟩
    · right
      have hsupp : φ.support = (insert (tailSeries S.k φ).order (R : Set ℕ)) := by
        have htail_ne : { g ∈ φ.support | ¬ IsInitNat ℕ S.k g }.Nonempty := by
          obtain ⟨g, hg⟩ := support_nonempty_iff.mpr ht
          rw [support_tailSeries] at hg; exact ⟨g, hg⟩
        have hpi_supp := congrArg HahnSeries.support hpi.symm
        rw [support_piK_of_tail_nonempty h0 hinit htail_ne] at hpi_supp
        set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail_ne
        have hq_ord : q = (tailSeries S.k φ).order := by
          have hq_tail : q ∈ (tailSeries S.k φ).support := by
            rw [support_tailSeries]
            exact (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail_ne
          have hord_tail : (tailSeries S.k φ).order ∈ { g ∈ φ.support | ¬ IsInitNat ℕ S.k g } := by
            rw [← support_tailSeries]
            exact (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr ht)
          exact le_antisymm
            ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail_ne hord_tail)
            (HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hq_tail))
        rw [hpi_supp, ← hq_ord]
        ext n; simp only [Set.mem_insert_iff, Finset.mem_coe, Set.mem_ofPred_eq,
          smul_eq_mul, mul_one]
        constructor
        · rintro (rfl | ⟨m, hmk, hm, hmq, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (mem_initFinset_iff.mpr ⟨hmk, by simpa [nsmul_eq_mul, mul_one] using hm⟩)
        · rintro (rfl | hn)
          · exact Or.inl rfl
          · obtain ⟨hnk, hn_mem⟩ := mem_initFinset_iff.mp hn
            simp only [nsmul_eq_mul, mul_one] at hn_mem
            have hnq : n < q := by
              have hni : ¬ IsInitNat ℕ S.k q :=
                ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail_ne).2
              rw [isInitNat_nat] at hni; omega
            exact Or.inr ⟨n, hnk, hn_mem, hnq, rfl⟩
      have hq_ge : S.k ≤ (tailSeries S.k φ).order := by
        have hm : (tailSeries S.k φ).order ∈ (tailSeries S.k φ).support :=
          (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr ht)
        rw [support_tailSeries] at hm
        exact not_lt.mp ((isInitNat_nat).not.mp hm.2)
      have hEq : pairToBoolHahn ℕ R (WithTop.some (tailSeries S.k φ).order) = φ := by
        apply boolHahn_ext_of_support
        rw [support_pairToBoolHahn_coe, hsupp]
        ext n; simp
      exact Set.mem_iUnion₂.mpr ⟨R, hR, ⟨(tailSeries S.k φ).order, ⟨hq_ge, by rw [hEq]; exact hφ⟩,
        hEq⟩⟩
  · rintro (⟨⟨R, hR, rfl⟩, hφ⟩ | h)
    · obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR
      have h0 : pairToBoolHahn ℕ R ⊤ ≠ 0 := by
        intro h0
        have hsup := congrArg HahnSeries.support h0
        rw [support_pairToBoolHahn_top, support_zero] at hsup
        obtain ⟨n, hn⟩ := hRne
        have : n ∈ (∅ : Set ℕ) := hsup ▸ ⟨n, hn, by simp⟩
        exact this
      refine ⟨hφ, h0, ?_⟩
      have hm := (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      rw [support_pairToBoolHahn_top] at hm
      rcases hm with ⟨n, hn, hEq⟩
      simp only [nsmul_eq_mul, mul_one] at hEq
      rw [isInitNat_nat]
      exact hEq ▸ Finset.mem_range.mp (hRk (Finset.mem_coe.mp hn))
    · obtain ⟨R, hR, q, ⟨hq_ge, hφ⟩, rfl⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR
      obtain ⟨r, hr⟩ := hRne
      have h0 : pairToBoolHahn ℕ R (WithTop.some q) ≠ 0 := by
        intro h0
        have hsup := congrArg HahnSeries.support h0
        rw [support_pairToBoolHahn_coe, support_zero] at hsup
        exact (Set.insert_nonempty _ _).ne_empty hsup
      refine ⟨hφ, h0, ?_⟩
      have hle : (pairToBoolHahn ℕ R (WithTop.some q)).order ≤ r :=
        HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp (by
          rw [support_pairToBoolHahn_coe]; right; exact ⟨r, Finset.mem_coe.mpr hr, by simp⟩))
      rw [isInitNat_nat]; exact lt_of_le_of_lt hle (Finset.mem_range.mp (hRk hr))

/-- Characterization of finiteness of `Sol_k(P, [k - 1])`: finite iff `P ∉ Y_asymp(S)`. -/
theorem finite_natElemSolSet_init_iff {S : SupportSet} (P : S.monomials → ℤ) :
    (elemInitPart ℕ S.k (natElemSolSet P)).Finite ↔ P ∉ asympInitSingLocus S := by
  rw [natElemSolSet_init_eq]
  have htop_fin : (((nonemptyInitSubsets S.k : Set (Finset ℕ)).image
      fun R ↦ pairToBoolHahn ℕ R ⊤) ∩ natElemSolSet P).Finite :=
    ((Finset.finite_toSet _).image _).inter_of_left _
  constructor
  · intro hfin hasymp
    obtain ⟨R, hR, hPR⟩ := mem_asympInitSingLocus_iff.mp hasymp
    have hsub : (fun q : ℕ ↦ pairToBoolHahn ℕ R (WithTop.some q)) ''
        { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P } ⊆
        (((nonemptyInitSubsets S.k : Set (Finset ℕ)).image fun R ↦ pairToBoolHahn ℕ R ⊤) ∩
          natElemSolSet P) ∪
        ⋃ R' ∈ nonemptyInitSubsets S.k,
          (fun q : ℕ ↦ pairToBoolHahn ℕ R' (WithTop.some q)) ''
            { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R' (WithTop.some q) ∈ natElemSolSet P } := by
      intro x hx; right; exact Set.mem_iUnion₂.mpr ⟨R, hR, hx⟩
    have himg_fin : ((fun q : ℕ ↦ pairToBoolHahn ℕ R (WithTop.some q)) ''
        { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P }).Finite :=
      hfin.subset hsub
    have hinj : Set.InjOn (fun q : ℕ ↦ pairToBoolHahn ℕ R (WithTop.some q))
        { q : ℕ | S.k ≤ q ∧ pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P } := by
      intro q₁ h₁ q₂ h₂ hEq
      have hsup := congrArg (tailSeries S.k) hEq
      have hRk := (mem_nonemptyInitSubsets_iff.mp hR).1
      have h1_ni : ¬ IsInitNat ℕ S.k q₁ := by rw [isInitNat_nat]; exact Nat.not_lt.mpr h₁.1
      have h2_ni : ¬ IsInitNat ℕ S.k q₂ := by rw [isInitNat_nat]; exact Nat.not_lt.mpr h₂.1
      have hord := congrArg HahnSeries.orderTop hsup
      dsimp only at hord
      rw [orderTop_tailSeries_pairToBoolHahn_coe hRk h1_ni,
        orderTop_tailSeries_pairToBoolHahn_coe hRk h2_ni, WithTop.coe_eq_coe] at hord
      exact hord
    have hq_fin := himg_fin.of_finite_image hinj
    have hq_inf := (mem_asympInitDiscLocus_iff_eventually_sol P
      (mem_nonemptyInitSubsets_iff.mp hR).1).1.mp hPR
    exact hq_inf hq_fin
  · intro hnot
    refine htop_fin.union ((Finset.finite_toSet (nonemptyInitSubsets S.k)).biUnion fun R hR ↦ ?_)
    have hPR : P ∉ asympInitDiscLocus S R := fun h ↦
      hnot (mem_asympInitSingLocus_iff.mpr ⟨R, hR, h⟩)
    have hq_fin : ({ q : ℕ | S.k ≤ q ∧
        pairToBoolHahn ℕ R (WithTop.some q) ∈ natElemSolSet P }).Finite := by
      by_contra hinf
      exact hPR ((mem_asympInitDiscLocus_iff_eventually_sol P
        (mem_nonemptyInitSubsets_iff.mp hR).1).1.mpr hinf)
    exact hq_fin.image _

/-- Main finiteness theorem (`thm:crit_fin`, repaired): `#Sol_k(P) < ∞` iff `P` is regular. -/
theorem finite_natElemSolSet_iff_isRegular {S : SupportSet} (P : S.monomials → ℤ) :
    (natElemSolSet P).Finite ↔ SupportSet.IsRegular P := by
  have hunion : natElemSolSet P =
      elemInitPart ℕ S.k (natElemSolSet P) ∪ elemTailPart ℕ S.k (natElemSolSet P) :=
    (elemInitPart_union_tail ℕ S.k (natElemSolSet P)).symm
  have htail_fin_iff : (elemTailPart ℕ S.k (natElemSolSet P)).Finite ↔ P ∉ minDegSingLocus S := by
    rw [natElemSolSet_tail_eq_minSolSet, ← Set.not_infinite]
    exact (natMinSolSetTail_infinite_iff P).not
  rw [SupportSet.isRegular_iff, mem_regSingLocus_iff, not_or,
    ← finite_natElemSolSet_init_iff P, ← htail_fin_iff]
  conv_lhs => rw [hunion, Set.finite_union]

/-- Corollary (`coro:coro1`, repaired): `P` is regular if and only if
(1) every `φ ∈ μ(P, [k - 1])` has the form `R ∪ {q}` (`∅ ≠ R ⊆ [k - 1]`, `q ≥ k`) and
`μ(P, [k - 1])` is finite, and (2) `μ(P, [k - 1]^c)` is finite (and empty if `S` is homogeneous). -/
theorem isRegular_iff_minSolSet_structure {S : SupportSet} (P : S.monomials → ℤ) :
    SupportSet.IsRegular P ↔
      ((∀ φ ∈ elemInitPart ℕ S.k (minSolSet (natSolSet P)),
          ∃ R ∈ nonemptyInitSubsets S.k, ∃ q : ℕ, S.k ≤ q ∧
            φ = pairToBoolHahn ℕ R (WithTop.some q)) ∧
        (elemInitPart ℕ S.k (minSolSet (natSolSet P))).Finite) ∧
      ((elemTailPart ℕ S.k (minSolSet (natSolSet P))).Finite ∧
        (S.IsHomogeneous → elemTailPart ℕ S.k (minSolSet (natSolSet P)) = ∅)) := by
  constructor
  · intro hreg
    have hnot : P ∉ regSingLocus S := hreg
    rw [mem_regSingLocus_iff, not_or] at hnot
    rcases hnot with ⟨hnot_asymp, hnot_min⟩
    have hel_fin := (finite_natElemSolSet_iff_isRegular P).mpr hreg
    have hmin_sub : minSolSet (natSolSet P) ⊆ natElemSolSet P := fun φ hφ ↦ by
      rw [mem_minSolSet_iff] at hφ
      have hφ' : φ ∈ minSolSet (tropSolSet (Nat.castAddMonoidHom ℝ) P) :=
        mem_minSolSet_iff.mpr
          ⟨mem_natSolSet_iff.mp hφ.1, fun ψ hψ hs ↦ hφ.2 ψ (mem_natSolSet_iff.mpr hψ) hs⟩
      have hel := (mem_elemSolSet_iff _).mp
        (minSolSet_tropSolSet_subset_elemSolSet shift_nat_exists _ P hφ')
      exact mem_natElemSolSet_iff.mpr ⟨mem_natSolSet_iff.mpr hel.1, hel.2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro φ hφ
      obtain ⟨hφ_min, hφ_init⟩ := mem_elemInitPart_iff.mp hφ
      have hmem : φ ∈ elemInitPart ℕ S.k (natElemSolSet P) :=
        mem_elemInitPart_iff.mpr ⟨hmin_sub hφ_min, hφ_init⟩
      rw [natElemSolSet_init_eq] at hmem
      rcases hmem with ⟨⟨R, hR, rfl⟩, _⟩ | htail
      · exfalso
        have hPR : P ∈ discInfBendLocus S R :=
          (pairToBoolHahn_top_mem_natSolSet_iff P hR).mp (minSolSet_subset _ hφ_min)
        exact hnot_asymp (singInitLocus_subset_asympInitSingLocus S
          (mem_singInitLocus_iff.mpr ⟨R, hR, hPR⟩))
      · obtain ⟨R, hR, q, ⟨hq_ge, _⟩, rfl⟩ := Set.mem_iUnion₂.mp htail
        exact ⟨R, hR, q, hq_ge, rfl⟩
    · exact ((finite_natElemSolSet_init_iff P).mpr hnot_asymp).subset fun φ h ↦
        mem_elemInitPart_iff.mpr ⟨hmin_sub (mem_elemInitPart_iff.mp h).1,
          (mem_elemInitPart_iff.mp h).2⟩
    · rw [← natElemSolSet_tail_eq_minSolSet]
      exact hel_fin.subset fun _ h ↦ (mem_elemTailPart_iff.mp h).1
    · intro hhom
      rw [minDegSingLocus_eq_homSingLocus hhom] at hnot_min
      exact (natMinSolSetTail_homogeneous hhom P).1 hnot_min
  · rintro ⟨⟨hform, hinit_fin⟩, ⟨htail_fin, _⟩⟩
    rw [SupportSet.isRegular_iff, mem_regSingLocus_iff, not_or]
    refine ⟨?_, ?_⟩
    · intro hasymp
      obtain ⟨R, hR, hPR⟩ := mem_asympInitSingLocus_iff.mp hasymp
      have hRk := (mem_nonemptyInitSubsets_iff.mp hR).1
      obtain ⟨Q, hQ⟩ :=
        (mem_asympInitDiscLocus_iff_eventually_sol P hRk).2.mp hPR
      let M : ℕ := max S.k Q
      have hmin_fin : (minSolSet (natSolSet P)).Finite := by
        rw [← elemInitPart_union_tail ℕ S.k (minSolSet (natSolSet P))]
        exact hinit_fin.union htail_fin
      have hex_inj : ∀ q : ℕ, M ≤ q →
          ∃ ψ ∈ minSolSet (natSolSet P),
            ψ.support ⊆ (pairToBoolHahn ℕ R (WithTop.some q)).support ∧
            q ∈ ψ.support := by
        intro q hq
        have hq_sol : pairToBoolHahn ℕ R (WithTop.some q) ∈ natSolSet P :=
          (mem_natElemSolSet_iff.mp (hQ q ((le_max_right S.k Q).trans hq))).1
        obtain ⟨ψ, hψ_min, hψ_sub⟩ :=
          exists_minimal_le_of_mem_tropSolSet shift_nat_exists (Nat.castAddMonoidHom ℝ)
            (mem_natSolSet_iff.mp hq_sol)
        have hψ_min' : ψ ∈ minSolSet (natSolSet P) := by
          rw [mem_minSolSet_iff] at hψ_min ⊢
          exact ⟨mem_natSolSet_iff.mpr hψ_min.1,
            fun η hη hs ↦ hψ_min.2 η (mem_natSolSet_iff.mp hη) hs⟩
        refine ⟨ψ, hψ_min', hψ_sub, ?_⟩
        by_contra hnq
        have hψ_sub_R : ψ.support ⊆ Set.Iio S.k := fun g hg ↦ by
          have hg' := hψ_sub hg
          rw [support_pairToBoolHahn_coe] at hg'
          rcases hg' with rfl | ⟨n, hn, hEq⟩
          · exact absurd hg hnq
          · simp only [nsmul_eq_mul, mul_one] at hEq
            exact hEq ▸ Finset.mem_range.mp (hRk hn)
        have hψ0 : ψ ≠ 0 := fun h ↦
          zero_notMem_tropSolSet _ P (h ▸ mem_natSolSet_iff.mp (minSolSet_subset _ hψ_min'))
        have hψ_init : IsInitNat ℕ S.k ψ.order := by
          rw [isInitNat_nat]
          exact hψ_sub_R ((mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hψ0))
        obtain ⟨R', hR', q', hq'_ge, hEqψ⟩ :=
          hform ψ ((mem_elemInitPart_of_ne_zero hψ0).mpr ⟨hψ_min', hψ_init⟩)
        have hq'_mem : q' ∈ ψ.support := by
          rw [hEqψ, support_pairToBoolHahn_coe]; exact Or.inl rfl
        have hq'_lt := hψ_sub_R hq'_mem
        rw [Set.mem_Iio] at hq'_lt
        omega
      let f : ℕ → HahnSeries ℕ BoolSemifield := fun q ↦
        if hq : M ≤ q then (hex_inj q hq).choose else 0
      have himg_sub : f '' Set.Ici M ⊆ minSolSet (natSolSet P) := by
        rintro _ ⟨q, hq, rfl⟩
        have hq' : M ≤ q := hq
        dsimp only [f]
        split_ifs
        exact (hex_inj q hq').choose_spec.1
      have hinj : Set.InjOn f (Set.Ici M) := by
        intro q₁ hq₁ q₂ hq₂ hEq
        have hq₁' : M ≤ q₁ := hq₁
        have hq₂' : M ≤ q₂ := hq₂
        dsimp only [f] at hEq
        split_ifs at hEq
        have h1_mem := (hex_inj q₁ hq₁').choose_spec.2.2
        have h1_sub := (hex_inj q₂ hq₂').choose_spec.2.1
        rw [hEq] at h1_mem
        have hm := h1_sub h1_mem
        rw [support_pairToBoolHahn_coe] at hm
        rcases hm with hqEq | ⟨n, hn, hEqn⟩
        · exact hqEq
        · have hnk := Finset.mem_range.mp (hRk (Finset.mem_coe.mp hn))
          simp only [nsmul_eq_mul, mul_one] at hEqn
          have hq₁_k : S.k ≤ q₁ := (le_max_left S.k Q).trans hq₁'
          exact absurd (hEqn ▸ hnk) (Nat.not_lt.mpr hq₁_k)
      exact (Set.Ici_infinite M).image hinj (hmin_fin.subset himg_sub)
    · rw [← Set.not_infinite] at htail_fin
      exact (natMinSolSetTail_infinite_iff P).not.mp htail_fin

end AsymptoticAndRegularity

/-! ### 3. Repaired cardinality bound and `Sol_k(P) \ μ(Sol(P))` -/

section CardinalityAndDifference

/-- Maximal sum `#Supp(M₁) + #Supp(M₂)` over distinct pairs `M₁ ≠ M₂` in `S`. -/
def maxPairSupportSum (S : SupportSet) : ℕ :=
  (S.monomials ×ˢ S.monomials).sup fun p ↦
    if p.1 = p.2 then 0 else p.1.support.card + p.2.support.card

theorem maxPairSupportSum_def (S : SupportSet) :
    maxPairSupportSum S = (S.monomials ×ˢ S.monomials).sup fun p ↦
      if p.1 = p.2 then 0 else p.1.support.card + p.2.support.card := by
  rfl

/-- Repaired `Prop L822`: every minimal solution `φ ∈ μ(P, [k - 1])` has at most
`min (max_{M₁ ≠ M₂ ∈ S} (#Supp(M₁) + #Supp(M₂))) (k + 1)` monomials. -/
theorem card_support_natMinSolSetInit_le {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℕ BoolSemifield}
    (hφ : φ ∈ elemInitPart ℕ S.k (minSolSet (natSolSet P))) :
    φ.support.ncard ≤ min (maxPairSupportSum S) (S.k + 1) := by
  obtain ⟨hφ_min, _, hφ_init⟩ := mem_elemInitPart_iff_ne_zero.mp hφ
  have hφ_min' : φ ∈ minSolSet (tropSolSet (Nat.castAddMonoidHom ℝ) P) :=
    mem_minSolSet_iff.mpr
      ⟨mem_natSolSet_iff.mp (mem_minSolSet_iff.mp hφ_min).1,
        fun ψ hψ hs ↦ (mem_minSolSet_iff.mp hφ_min).2 ψ (mem_natSolSet_iff.mpr hψ) hs⟩
  have hφ_el := minSolSet_tropSolSet_subset_elemSolSet shift_nat_exists _ P hφ_min'
  have hpi : piK S.k φ = φ := (mem_elemSolSet_iff _).mp hφ_el |>.2
  have hbend := (mem_natSolSet_iff.mp (mem_minSolSet_iff.mp hφ_min).1)
  rw [mem_tropSolSet_iff, isBendPoint_iff] at hbend
  rcases hbend with ⟨hne_top, M₁, _, M₂, _, hM12, hfm₁, hfm₂⟩
  have hne0 : ∀ M ∈ ({M₁, M₂} : Finset S.monomials), ∀ j ∈ M.1.support,
      tropDeriv^[j] φ ≠ 0 := by
    intro M hM j hj h0
    have hinf_eq : otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M =
        S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ) := by
      rcases Finset.mem_insert.mp hM with rfl | hM2
      · exact hfm₁
      · rw [Finset.mem_singleton.mp hM2]; exact hfm₂
    have hnt : otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M ≠ ⊤ := hinf_eq.symm ▸ hne_top
    rw [otdeTermOrd_apply] at hnt
    have hdm0 : diffMonomialEval M.1 φ = 0 := by
      rw [diffMonomialEval_def, Finsupp.prod]
      have hm_pos : 0 < M.1 j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      exact Finset.prod_eq_zero hj (by rw [h0, zero_pow hm_pos.ne'])
    simp [hdm0] at hnt
  let witness : ℕ → ℕ := fun j ↦ (tropDeriv^[j] φ).order + j
  let F : Finset ℕ := (M₁.1.support.image witness) ∪ (M₂.1.support.image witness)
  have hF_sub : (F : Set ℕ) ⊆ φ.support := by
    intro g hg
    rw [Finset.mem_coe, Finset.mem_union] at hg
    rcases hg with hg | hg <;> rw [Finset.mem_image] at hg <;> rcases hg with ⟨j, hj, rfl⟩
    · have h0 := hne0 M₁ (Finset.mem_insert_self _ _) j hj
      have hm : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] φ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      simpa [witness, nsmul_eq_mul, mul_one] using
        ((mem_support_iterate_tropDeriv φ j _).mp hm).1
    · have h0 := hne0 M₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) j hj
      have hm : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] φ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      simpa [witness, nsmul_eq_mul, mul_one] using
        ((mem_support_iterate_tropDeriv φ j _).mp hm).1
  let ψ : HahnSeries ℕ BoolSemifield := ofFinset ℕ F
  have hψ_sub : ψ.support ⊆ φ.support := by rw [support_ofFinset]; exact hF_sub
  have hder_le : ∀ j : ℕ, (tropDeriv^[j] φ).orderTop ≤ (tropDeriv^[j] ψ).orderTop := by
    intro j
    by_cases h0 : tropDeriv^[j] ψ = 0
    · simp [h0]
    · have hm : (tropDeriv^[j] ψ).order ∈ (tropDeriv^[j] ψ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      obtain ⟨hmem_ψ, hna⟩ := (mem_support_iterate_tropDeriv ψ j _).mp hm
      have hmem_φ : (tropDeriv^[j] ψ).order + j • (1 : ℕ) ∈ φ.support := hψ_sub hmem_ψ
      have hm_φ : (tropDeriv^[j] ψ).order ∈ (tropDeriv^[j] φ).support :=
        (mem_support_iterate_tropDeriv φ j _).mpr ⟨hmem_φ, hna⟩
      rw [← order_eq_orderTop_of_ne_zero h0]
      exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hm_φ)
  have hterm_le : ∀ M : S.monomials,
      otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M ≤
        otdeTermOrd (Nat.castAddMonoidHom ℝ) P ψ M := by
    intro M
    simp only [otdeTermOrd_apply]
    refine add_le_add le_rfl ?_
    rw [orderTop_diffMonomialEval, orderTop_diffMonomialEval, Finsupp.sum, Finsupp.sum]
    have hsum_map : ∀ (s : Finset ℕ) (f : ℕ → WithTop ℕ),
        WithTop.map (Nat.castAddMonoidHom ℝ) (∑ i ∈ s, f i) =
          ∑ i ∈ s, WithTop.map (Nat.castAddMonoidHom ℝ) (f i) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, WithTop.map_add, ih]
    rw [hsum_map, hsum_map]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmap_mono : ∀ {x y : WithTop ℕ}, x ≤ y →
        WithTop.map (Nat.castAddMonoidHom ℝ) x ≤
          WithTop.map (Nat.castAddMonoidHom ℝ) y := by
      intro x y hxy
      induction x using WithTop.recTopCoe with
      | top => rw [top_le_iff.mp hxy]
      | coe a =>
        induction y using WithTop.recTopCoe with
        | top => simp
        | coe b =>
          rw [WithTop.coe_le_coe] at hxy
          rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
          exact Nat.cast_le.mpr hxy
    have hns : ∀ m : ℕ, ∀ x y : WithTop ℕ, x ≤ y →
        WithTop.map (Nat.castAddMonoidHom ℝ) (m • x) ≤
          WithTop.map (Nat.castAddMonoidHom ℝ) (m • y) := by
      intro m x y hxy; induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul, succ_nsmul, WithTop.map_add, WithTop.map_add]
        exact add_le_add ih (hmap_mono hxy)
    exact hns (M.1 j) _ _ (hder_le j)
  have hterm_eq : ∀ M ∈ ({M₁, M₂} : Finset S.monomials),
      otdeTermOrd (Nat.castAddMonoidHom ℝ) P ψ M =
        otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M := by
    intro M hM
    apply le_antisymm _ (hterm_le M)
    have hder_eq : ∀ j ∈ M.1.support,
        (tropDeriv^[j] ψ).orderTop = (tropDeriv^[j] φ).orderTop := by
      intro j hj
      apply le_antisymm _ (hder_le j)
      have h0 : tropDeriv^[j] φ ≠ 0 := hne0 M hM j hj
      have hw : witness j ∈ F := by
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hM with rfl | hM2
        · left; exact Finset.mem_image_of_mem witness hj
        · right; rw [Finset.mem_singleton] at hM2; subst hM2
          exact Finset.mem_image_of_mem witness hj
      have hm_ψ : witness j ∈ ψ.support := by rw [support_ofFinset]; exact hw
      have hm_phi : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] φ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      have hna := ((mem_support_iterate_tropDeriv φ j _).mp hm_phi).2
      have hmem_dj : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] ψ).support := by
        rw [mem_support_iterate_tropDeriv]
        refine ⟨?_, hna⟩
        simpa [witness, nsmul_eq_mul, mul_one] using hm_ψ
      rw [← order_eq_orderTop_of_ne_zero h0]
      exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hmem_dj)
    simp only [otdeTermOrd_apply, orderTop_diffMonomialEval, Finsupp.sum]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hder_eq j hj]]
  have hinf_ψ : S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P ψ) =
      S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ) := by
    apply le_antisymm
    · calc S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P ψ)
          ≤ otdeTermOrd (Nat.castAddMonoidHom ℝ) P ψ M₁ :=
            Finset.inf_le (Finset.mem_attach _ _)
        _ = otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M₁ :=
            hterm_eq M₁ (Finset.mem_insert_self _ _)
        _ = S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ) := hfm₁
    · exact Finset.le_inf fun M _ ↦
        (Finset.inf_le (Finset.mem_attach _ M)).trans (hterm_le M)
  have hψ_sol : ψ ∈ natSolSet P := by
    rw [mem_natSolSet_iff, mem_tropSolSet_iff, isBendPoint_iff, hinf_ψ]
    refine ⟨hne_top, M₁, Finset.mem_attach _ _, M₂, Finset.mem_attach _ _, hM12, ?_, ?_⟩
    · rw [hterm_eq M₁ (Finset.mem_insert_self _ _)]; exact hfm₁
    · rw [hterm_eq M₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]; exact hfm₂
  have hψ_eq : ψ = φ := (mem_minSolSet_iff.mp hφ_min).2 ψ hψ_sol hψ_sub
  have hsupp_eq : φ.support = (F : Set ℕ) := by rw [← hψ_eq, support_ofFinset]
  have hncard_eq : φ.support.ncard = F.card := by rw [hsupp_eq, Set.ncard_coe_finset]
  rw [hncard_eq, le_min_iff]
  refine ⟨?_, ?_⟩
  · have hM12' : M₁.1 ≠ M₂.1 := fun hEq ↦ hM12 (Subtype.ext hEq)
    have hle1 : F.card ≤ M₁.1.support.card + M₂.1.support.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hle2 : M₁.1.support.card + M₂.1.support.card ≤ maxPairSupportSum S := by
      have hsup := Finset.le_sup (f := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦
          if p.1 = p.2 then 0 else p.1.support.card + p.2.support.card)
        (Finset.mem_product.mpr ⟨M₁.2, M₂.2⟩ : (M₁.1, M₂.1) ∈ S.monomials ×ˢ S.monomials)
      simp only [hM12', ↓reduceIte] at hsup
      exact hsup
    exact hle1.trans hle2
  · have hpi_card : F.card ≤ S.k + 1 := by
      by_cases htail0 : tailSeries S.k φ = 0
      · have hsub_rng : F ⊆ Finset.range S.k := fun n hn ↦ by
          have hn' : n ∈ φ.support := by rw [hsupp_eq]; exact hn
          have hnk : n < S.k := by
            by_contra hge
            have hmt : n ∈ (tailSeries S.k φ).support := by
              rw [support_tailSeries]; exact ⟨hn', by rw [isInitNat_nat]; exact hge⟩
            rw [htail0, support_zero] at hmt; exact hmt
          exact Finset.mem_range.mpr hnk
        exact (Finset.card_le_card hsub_rng).trans (by rw [Finset.card_range]; omega)
      · have h0 : φ ≠ 0 := fun h ↦
          zero_notMem_tropSolSet _ P (h ▸ mem_natSolSet_iff.mp (mem_minSolSet_iff.mp hφ_min).1)
        have htail_ne : { g ∈ φ.support | ¬ IsInitNat ℕ S.k g }.Nonempty := by
          obtain ⟨g, hg⟩ := support_nonempty_iff.mpr htail0
          rw [support_tailSeries] at hg; exact ⟨g, hg⟩
        have hpi_supp := congrArg HahnSeries.support hpi.symm
        rw [support_piK_of_tail_nonempty h0 hφ_init htail_ne] at hpi_supp
        set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail_ne
        have hsub_ins : F ⊆ insert q (Finset.range S.k) := fun n hn ↦ by
          have hn' : n ∈ φ.support := hsupp_eq ▸ Finset.mem_coe.mpr hn
          rw [hpi_supp, Set.mem_insert_iff] at hn'
          rcases hn' with rfl | ⟨m, hmk, _, _, hEq⟩
          · exact Finset.mem_insert_self _ _
          · simp only [nsmul_eq_mul, mul_one] at hEq
            exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (hEq ▸ hmk))
        exact (Finset.card_le_card hsub_ins).trans
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_range]))
    exact hpi_card

/-- Linear case specialization (`Ex L831-833`): `maxPairSupportSum S = 2`. -/
theorem maxPairSupportSum_linear {S : SupportSet} (hlin : S.IsLinear) :
    maxPairSupportSum S = 2 := by
  have hall1 : ∀ M ∈ S.monomials, M.support.card = 1 := by
    intro M hM
    rw [(S.isLinear_iff).mp hlin, Finset.mem_image] at hM
    rcases hM with ⟨j, _, rfl⟩
    rw [Finsupp.support_single j one_ne_zero, Finset.card_singleton]
  apply le_antisymm
  · rw [maxPairSupportSum_def, Finset.sup_le_iff]
    intro ⟨M₁, M₂⟩ hM
    rw [Finset.mem_product] at hM
    split_ifs
    · omega
    · rw [hall1 M₁ hM.1, hall1 M₂ hM.2]
  · obtain ⟨M₁, hM₁, M₂, hM₂, hM12⟩ := Finset.one_lt_card.mp S.one_lt_card
    have hsup := Finset.le_sup (f := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦
        if p.1 = p.2 then 0 else p.1.support.card + p.2.support.card)
      (Finset.mem_product.mpr ⟨hM₁, hM₂⟩ : (M₁, M₂) ∈ S.monomials ×ˢ S.monomials)
    simp only [hM12, ↓reduceIte, hall1 M₁ hM₁, hall1 M₂ hM₂] at hsup
    exact hsup

/-- Difference `Sol_k(P) \ μ(Sol(P)) = Sol_k(P, [k - 1]) \ μ(P, [k - 1])`
(`eq:difference_between_k_and_min`, `GLV.tex:836-841`). -/
theorem natElemSolSet_sdiff_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    natElemSolSet P \ minSolSet (natSolSet P) =
      elemInitPart ℕ S.k (natElemSolSet P) \ elemInitPart ℕ S.k (minSolSet (natSolSet P)) := by
  have htail := natElemSolSet_tail_eq_minSolSet P
  ext φ; constructor
  · rintro ⟨hφ, hnmin⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_natSolSet_iff.mp (mem_natElemSolSet_iff.mp hφ).1)
    have hinit : IsInitNat ℕ S.k φ.order := by
      by_contra hni
      have hm : φ ∈ elemTailPart ℕ S.k (natElemSolSet P) :=
        (mem_elemTailPart_of_ne_zero h0).mpr ⟨hφ, hni⟩
      rw [htail] at hm
      exact hnmin (mem_elemTailPart_iff.mp hm).1
    exact ⟨(mem_elemInitPart_of_ne_zero h0).mpr ⟨hφ, hinit⟩,
      fun h ↦ hnmin (mem_elemInitPart_iff.mp h).1⟩
  · rintro ⟨hφ, hn⟩
    obtain ⟨hφ_el, hinit⟩ := mem_elemInitPart_iff.mp hφ
    exact ⟨hφ_el, fun hm ↦ hn (mem_elemInitPart_iff.mpr ⟨hm, hinit⟩)⟩

end CardinalityAndDifference

end Papers.arxiv_2606_21829
