module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2601_12165.DiscreteRenewal
public import Papers.arxiv_2601_12165.FactorizationAndEGap

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renewal Asymptotics for Cylinder FQHE Wavefunction Norms (Appendix A.3)

Formalization of Appendix A.3 (`FQHS_as_MPS_Arxiv.tex`, lines 2156--2188, Corollary & `eq:pressure`)
and explicit counterexamples for the source discrepancies in `eq:pressure` and lines 2175--2180.

## Main declarations

- `laughlinIrredSeq`, `laughlinNormSeq`, `isDiscreteRenewalSeq_laughlinNormSeq`: pure Laughlin
  (`b = 0`) irreducible and full norm-square sequences and their exact discrete renewal equation.
- `rightBoundaryVoid`, `rightBoundaryNormSeq`, `rightBoundarySourceSeq`,
  `isDiscreteRenewalSeq_rightBoundaryNormSeq`: bulk-Laughlin / right-boundary thinned-out state
  `b = (0, ..., 0, b^{(2)})` and its exact shifted discrete renewal equation.
- `laughlinIrredSeq_two_pos`: strict positivity `0 < ‖Ψ̂_{0,2}‖²` for `2 ≤ q`.
- `laughlinRadius`, `seriesRadius_laughlinNormSeq_eq`, `laughlinRadius_lt_one`,
  `tendsto_log_laughlinNorm_div`: Fekete limit `lim_{N→∞} (ln ‖Ψ_{0,N}‖²) / N = -ln r = sup_{N≥1}`
  and `r⁻¹ > 1` for `2 ≤ q`.
- `norm_sq_rightBoundaryVoid_sandwich`, `tendsto_log_rightBoundaryVoid_div`: unconditional two-sided
  comparison and independence of the asymptotic log-norm rate from `b₂`.
- `rightBoundary_renewal_exp_convergence`: exponential convergence `|D_m r^m - β̃(r)/μ| ≤ M₀ R⁻ᵐ`.
- `erratum_pressure_fermion_laughlin_counterexample`,
  `erratum_pressure_boson_large_gamma_counterexample`: counterexamples to literal `eq:pressure`
  (see `README.md#formalization-notes`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open Filter Topology
open scoped ENNReal NNReal MvPolynomial

/-! ### 1. Pure Laughlin (`b = 0`) and Right-Boundary Thinned-Out Renewal Sequences -/

section RenewalEquations

/-- Irreducible norm-square kernel `α_n = ‖Ψ̂_{0,n}‖²` (`n ≥ 1`, `0` at `n = 0`) for the pure
Laughlin state `b = 0` on the cylinder. -/
@[expose] def laughlinIrredSeq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖cylIrredWavefn q γ (0 : OrdPartition n)‖ ^ 2

/-- Full norm-square sequence `C_n = ‖Ψ_{0,n}‖²` (`n ≥ 1`, `0` at `n = 0`) for the pure Laughlin
state `b = 0` on the cylinder. -/
@[expose] def laughlinNormSeq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2

/-- Void partition `b = (0, ..., 0, b₂) ∈ ℕ₀^N` (`N ≥ M`) modeling a bulk Laughlin state with
right-boundary thinning `b₂ : OrdPartition M` (`FQHS_as_MPS_Arxiv.tex`, line 2160). -/
@[expose] def rightBoundaryVoid {M : ℕ} (b₂ : OrdPartition M) (N : ℕ) (hMN : M ≤ N) :
    OrdPartition N :=
  (bConcat (0 : OrdPartition (N - M)) b₂).cast (Nat.sub_add_cancel hMN)

/-- Shifted norm-square sequence `D_m = ‖Ψ_{(0^m, b₂), m+M}‖²` (`m ≥ 1`, `0` at `m = 0`), so that
`‖Ψ_{rightBoundaryVoid b₂ N hMN, N}‖² = D_{N - M}` for all `N > M`. -/
@[expose] def rightBoundaryNormSeq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M : ℕ} (b₂ : OrdPartition M)
    (m : ℕ) : ℝ :=
  if m = 0 then 0 else ‖cylWavefn q γ (bConcat (0 : OrdPartition m) b₂)‖ ^ 2

/-- First segment length of `seg : Segmentation K` (`0` on `Segmentation.empty`). -/
@[expose] def Segmentation.firstPart {K : ℕ} (seg : Segmentation K) : ℕ :=
  seg.parts.headD 0

/-- Right-boundary source sequence `β̃_m` (`m ≥ 1`, `0` at `m = 0`) collecting segmentations of
`(0^m, b₂)` whose first irreducible block has length `≥ m` (no renewal in `{1, ..., m - 1}`). -/
@[expose] def rightBoundarySourceSeq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M : ℕ} (b₂ : OrdPartition M)
    (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation (m + M) ↦ m ≤ seg.firstPart),
      ‖cylSegWavefn q γ (bConcat (0 : OrdPartition m) b₂) seg‖ ^ 2

@[simp] private lemma zero_ordPartition_lastVal (N : ℕ) : (0 : OrdPartition N).lastVal = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · rw [OrdPartition.lastVal_of_pos _ h]; rfl

@[simp] theorem voidSegment_zero_eq {N : ℕ} (a c : ℕ) (hc : c ≤ N) :
    voidSegment (0 : OrdPartition N) a c hc = 0 :=
  OrdPartition.ext (funext fun i ↦ by simp [voidSegment_apply])

@[simp] theorem bConcat_zero_zero (N₁ N₂ : ℕ) :
    bConcat (0 : OrdPartition N₁) (0 : OrdPartition N₂) = 0 :=
  OrdPartition.ext (funext fun k ↦ by
    by_cases hk : k.1 < N₁
    · rw [bConcat_apply_lt _ _ hk]; rfl
    · rw [bConcat_apply_ge _ _ (not_lt.mp hk), zero_ordPartition_lastVal]; rfl)

private lemma bConcat_zero_assoc (m₁ m₂ : ℕ) {M : ℕ} (b₂ : OrdPartition M) :
    (bConcat (0 : OrdPartition m₁) (bConcat (0 : OrdPartition m₂) b₂)).cast
      (Nat.add_assoc m₁ m₂ M).symm = bConcat (0 : OrdPartition (m₁ + m₂)) b₂ :=
  OrdPartition.ext (funext fun k ↦ by
    simp only [OrdPartition.cast_apply]
    by_cases hk1 : k.1 < m₁
    · rw [bConcat_apply_lt _ _ (by simpa using hk1),
        bConcat_apply_lt _ _ (hk1.trans_le (Nat.le_add_right m₁ m₂))]; rfl
    · by_cases hk2 : k.1 < m₁ + m₂
      · have hge1 := not_lt.mp hk1
        rw [bConcat_apply_ge _ _ (by simpa using hge1), bConcat_apply_lt _ _ hk2,
          bConcat_apply_lt _ _ (by simp; omega), zero_ordPartition_lastVal]; rfl
      · have hge1 := not_lt.mp hk1
        have hge2 := not_lt.mp hk2
        rw [bConcat_apply_ge _ _ (by simpa using hge1), bConcat_apply_ge _ _ hge2,
          bConcat_apply_ge _ _ (by simp; omega), zero_ordPartition_lastVal,
          zero_ordPartition_lastVal, zero_ordPartition_lastVal, zero_add, zero_add, zero_add]
        exact congrArg b₂ (Fin.ext (by simp; omega)))

/-- For `N > M`, `‖Ψ_{rightBoundaryVoid b₂ N, N}‖² = rightBoundaryNormSeq q γ b₂ (N - M)`. -/
theorem norm_sq_rightBoundaryVoid_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ}
    (b₂ : OrdPartition M) (hMN : M < N) :
    ‖cylWavefn q γ (rightBoundaryVoid b₂ N hMN.le)‖ ^ 2 =
      rightBoundaryNormSeq q γ b₂ (N - M) := by
  rw [rightBoundaryVoid, norm_sq_cylWavefn_cast, rightBoundaryNormSeq,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Pure Laughlin renewal equation (`FQHS_as_MPS_Arxiv.tex`, line 2158):
`laughlinNormSeq q γ` satisfies `IsDiscreteRenewalSeq (laughlinIrredSeq q γ) (laughlinIrredSeq q γ)`
for `1 ≤ q`. -/
theorem isDiscreteRenewalSeq_laughlinNormSeq {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    IsDiscreteRenewalSeq (laughlinIrredSeq q γ) (laughlinIrredSeq q γ) (laughlinNormSeq q γ) := by
  intro n hn
  rw [laughlinNormSeq, laughlinIrredSeq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    norm_sq_cylWavefn_eq_irred_add_sum hq hn γ 0, add_comm]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico 1 n)]
  have heq : Finset.Ioo 0 n = Finset.Ico 1 n := by
    ext s; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1, heq ▸ s.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun s _ ↦ ⟨⟨s.1, heq.symm ▸ s.2⟩, Finset.mem_attach _ _, rfl⟩) fun s _ ↦ ?_
  obtain ⟨hs1, hsn⟩ := Finset.mem_Ioo.mp s.2
  dsimp only
  rw [laughlinIrredSeq, laughlinNormSeq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    voidSegment_zero_eq, voidSegment_zero_eq]

/-- Exact discrete renewal equation (`1 ≤ q`) for `rightBoundaryNormSeq q γ b₂` with kernel
`laughlinIrredSeq q γ` and source `rightBoundarySourceSeq q γ b₂`. -/
theorem isDiscreteRenewalSeq_rightBoundaryNormSeq {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    {M : ℕ} (b₂ : OrdPartition M) :
    IsDiscreteRenewalSeq (laughlinIrredSeq q γ) (rightBoundarySourceSeq q γ b₂)
      (rightBoundaryNormSeq q γ b₂) := by
  classical
  intro m hm
  rw [rightBoundaryNormSeq, rightBoundarySourceSeq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    norm_sq_cylWavefn_eq_sum_segWavefn hq γ (bConcat (0 : OrdPartition m) b₂),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun seg : Segmentation (m + M) ↦ m ≤ seg.firstPart), add_comm]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico 1 m)]
  have hterm : ∀ j ∈ (Finset.Ico 1 m).attach,
      laughlinIrredSeq q γ j.1 * rightBoundaryNormSeq q γ b₂ (m - j.1) =
        ∑ tail : Segmentation (m - j.1 + M),
          ‖cylSegWavefn q γ (bConcat (0 : OrdPartition m) b₂)
            (((Segmentation.single j.1 (Finset.mem_Ico.mp j.2).1).append tail).cast
              (by have := (Finset.mem_Ico.mp j.2).2; omega))‖ ^ 2 := by
    intro j _
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp j.2
    rw [laughlinIrredSeq, rightBoundaryNormSeq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      norm_sq_cylWavefn_eq_sum_segWavefn hq γ (bConcat (0 : OrdPartition (m - j.1)) b₂),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    rw [← cylSegWavefn_single q γ hj1 (0 : OrdPartition j.1),
      ← norm_sq_cylSegWavefn_append hq γ (0 : OrdPartition j.1)
        (bConcat (0 : OrdPartition (m - j.1)) b₂)]
    have heqN : j.1 + (m - j.1 + M) = m + M := by omega
    have hb_eq : (bConcat (0 : OrdPartition j.1)
        (bConcat (0 : OrdPartition (m - j.1)) b₂)).cast heqN =
        bConcat (0 : OrdPartition m) b₂ := by
      have ha := bConcat_zero_assoc j.1 (m - j.1) b₂
      refine OrdPartition.ext (funext fun k ↦ ?_)
      have hk := congrArg (fun p : OrdPartition (j.1 + (m - j.1) + M) ↦
        p ⟨k.1, by omega⟩) ha
      simp only [OrdPartition.cast_apply] at hk ⊢
      have hcast_eq : Fin.cast heqN.symm k =
          Fin.cast (Nat.add_assoc j.1 (m - j.1) M) ⟨k.1, by omega⟩ := Fin.ext rfl
      rw [hcast_eq, hk]
      by_cases hlt : k.1 < m
      · rw [bConcat_apply_lt _ _ (by simp; omega), bConcat_apply_lt _ _ hlt]; rfl
      · rw [bConcat_apply_ge _ _ (by simp; omega), bConcat_apply_ge _ _ (not_lt.mp hlt),
          zero_ordPartition_lastVal, zero_ordPartition_lastVal, zero_add, zero_add]
        exact congrArg b₂ (Fin.ext (by simp; omega))
    have hcast : ∀ {A B : ℕ} (h : A = B) (c : OrdPartition A) (sg : Segmentation A),
        ‖cylSegWavefn q γ c sg‖ ^ 2 = ‖cylSegWavefn q γ (c.cast h) (sg.cast h)‖ ^ 2 := by
      intro A B h c sg; subst h
      have hc0 : c.cast rfl = c := by ext i; rfl
      simp [hc0]
    rw [hcast heqN, hb_eq]
  rw [Finset.sum_congr rfl hterm]
  refine Eq.trans ?_ (Finset.sum_sigma (Finset.Ico 1 m).attach
    (fun x ↦ (Finset.univ : Finset (Segmentation (m - x.1 + M))))
    (fun p ↦ ‖cylSegWavefn q γ (bConcat (0 : OrdPartition m) b₂)
      (((Segmentation.single p.1.1 (Finset.mem_Ico.mp p.1.2).1).append p.2).cast
        (by have := (Finset.mem_Ico.mp p.1.2).2; omega))‖ ^ 2))
  symm
  refine Finset.sum_bij
    (fun p _ ↦
      ((Segmentation.single p.1.1 (Finset.mem_Ico.mp p.1.2).1).append p.2).cast
        (by have := (Finset.mem_Ico.mp p.1.2).2; omega))
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hjm := (Finset.mem_Ico.mp p.1.2).2
      simp [Segmentation.firstPart, Segmentation.parts_single]; omega⟩)
    (fun p₁ _ p₂ _ heq ↦ by
      have hp := congrArg Segmentation.parts heq
      simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
        List.singleton_append, List.cons.injEq] at hp
      obtain ⟨hj_eq, ht_eq⟩ := hp
      have hp1 : p₁.1 = p₂.1 := Subtype.ext hj_eq
      cases p₁ with | mk j₁ t₁ =>
      cases p₂ with | mk j₂ t₂ =>
      dsimp only at hp1 ht_eq; subst hp1
      exact Sigma.ext rfl (heq_of_eq (Segmentation.ext ht_eq)))
    (fun seg hseg ↦ by
      have hlt : seg.firstPart < m := not_le.mp (Finset.mem_filter.mp hseg).2
      rcases hp : seg.parts with _ | ⟨a, as⟩
      · have hs := seg.parts_sum; rw [hp, List.sum_nil] at hs; omega
      · have ha1 : 1 ≤ a := seg.parts_pos a (hp ▸ List.mem_cons_self)
        have ham : a < m := by simpa [Segmentation.firstPart, hp] using hlt
        have hs := seg.parts_sum; rw [hp, List.sum_cons] at hs
        let jSub : { x // x ∈ Finset.Ico 1 m } := ⟨a, Finset.mem_Ico.mpr ⟨ha1, ham⟩⟩
        let tSub : Segmentation (m - a + M) :=
          ⟨as, fun x hx ↦ seg.parts_pos x (hp ▸ List.mem_cons_of_mem a hx), by omega⟩
        refine ⟨⟨jSub, tSub⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩,
          Segmentation.ext (by simp [jSub, tSub, Segmentation.parts_single, hp])⟩)
    fun _ _ ↦ rfl

/-- When `M = 0`, `rightBoundarySourceSeq q γ b₂` coincides with `laughlinIrredSeq q γ`. -/
theorem rightBoundarySourceSeq_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (b₀ : OrdPartition 0)
    (m : ℕ) : rightBoundarySourceSeq q γ b₀ m = laughlinIrredSeq q γ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rightBoundarySourceSeq, laughlinIrredSeq]
  · rw [rightBoundarySourceSeq, laughlinIrredSeq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
    have hf : Finset.univ.filter (fun seg : Segmentation (m + 0) ↦ m ≤ seg.firstPart) =
        {Segmentation.single (m + 0) (by omega)} := by
      ext seg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hge
        rcases hp : seg.parts with _ | ⟨a, as⟩
        · have hs := seg.parts_sum; rw [hp, List.sum_nil] at hs; omega
        · have ham : m ≤ a := by simpa [Segmentation.firstPart, hp] using hge
          have hs := seg.parts_sum; rw [hp, List.sum_cons] at hs
          rcases as with _ | ⟨a₂, as'⟩
          · simp only [List.sum_nil, add_zero] at hs
            exact Segmentation.ext (by simp [hp, Segmentation.parts_single, hs])
          · have ha₂ := seg.parts_pos a₂ (hp ▸ List.mem_cons_of_mem a List.mem_cons_self)
            simp only [List.sum_cons] at hs; omega
      · rintro rfl; simp [Segmentation.firstPart, Segmentation.parts_single]
    rw [hf, Finset.sum_singleton, cylSegWavefn_single]
    have hb : bConcat (0 : OrdPartition m) b₀ = (0 : OrdPartition m).cast (Nat.add_zero m).symm :=
      OrdPartition.ext (funext fun k ↦ by
        rw [bConcat_apply_lt _ _ k.isLt, OrdPartition.cast_apply]; rfl)
    rw [hb, norm_sq_cylIrredWavefn_cast]

/-- Normalization `laughlinIrredSeq q γ 1 = 1` for `1 ≤ q`. -/
theorem laughlinIrredSeq_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    laughlinIrredSeq q γ 1 = 1 := by
  rw [laughlinIrredSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    norm_sq_cylIrredWavefn_length_one hq]

/-- Nonnegativity of `laughlinIrredSeq`. -/
theorem laughlinIrredSeq_nonneg (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (n : ℕ) :
    0 ≤ laughlinIrredSeq q γ n := by
  dsimp [laughlinIrredSeq]; split_ifs <;> positivity

/-- Nonnegativity of `rightBoundarySourceSeq`. -/
theorem rightBoundarySourceSeq_nonneg (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M : ℕ}
    (b₂ : OrdPartition M) (m : ℕ) : 0 ≤ rightBoundarySourceSeq q γ b₂ m := by
  dsimp [rightBoundarySourceSeq]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positivity `1 ≤ rightBoundarySourceSeq q γ b₂ 1` (`1 ≤ q`). -/
theorem one_le_rightBoundarySourceSeq_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    {M : ℕ} (b₂ : OrdPartition M) : 1 ≤ rightBoundarySourceSeq q γ b₂ 1 := by
  classical
  rw [rightBoundarySourceSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  have hf : Finset.univ.filter (fun seg : Segmentation (1 + M) ↦ 1 ≤ seg.firstPart) =
      Finset.univ := by
    ext seg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp : seg.parts with _ | ⟨a, as⟩
    · have hs := seg.parts_sum; rw [hp, List.sum_nil] at hs; omega
    · simpa [Segmentation.firstPart, hp] using seg.parts_pos a (hp ▸ List.mem_cons_self)
  rw [hf, ← norm_sq_cylWavefn_eq_sum_segWavefn hq γ]
  exact one_le_norm_sq_cylWavefn hq γ _

/-- Exponential decay `laughlinIrredSeq q γ n ≤ exp(-C_q(γ) q (n - 1))` (`1 ≤ q`, `0 < C_q(γ)`). -/
theorem laughlinIrredSeq_le {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {n : ℕ} (hn : 1 ≤ n) :
    laughlinIrredSeq q γ n ≤ Real.exp (-cylDecayRate q γ * (q : ℝ) * ((n : ℝ) - 1)) := by
  rw [laughlinIrredSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  refine (norm_sq_cylIrredWavefn_le_q_pred hq hn hγ 0).trans_eq ?_
  congr 1; push_cast [Nat.cast_sub hn]; ring

/-- Exponential decay of `rightBoundarySourceSeq q γ b₂ m` (`1 ≤ q`, `0 < C_q(γ)`):
`rightBoundarySourceSeq q γ b₂ m ≤ (M + 1) ‖Ψ_{b₂, M}‖² exp(-C_q(γ) q (m - 1))`. -/
theorem rightBoundarySourceSeq_le {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) {m : ℕ} (hm : 1 ≤ m) :
    rightBoundarySourceSeq q γ b₂ m ≤
      ((M + 1 : ℝ) * ‖cylWavefn q γ b₂‖ ^ 2) *
        Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) := by
  classical
  rw [rightBoundarySourceSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  let b := bConcat (0 : OrdPartition m) b₂
  let fiber (s : ℕ) : Finset (Segmentation (m + M)) :=
    Finset.univ.filter fun seg ↦ seg.firstPart = s
  have hpart : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation (m + M) ↦ m ≤ seg.firstPart),
        ‖cylSegWavefn q γ b seg‖ ^ 2 =
      ∑ s ∈ Finset.Icc m (m + M), ∑ seg ∈ fiber s, ‖cylSegWavefn q γ b seg‖ ^ 2 := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext seg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, fiber]
      refine ⟨fun hge ↦ ⟨seg.firstPart, ⟨hge, ?_⟩, rfl⟩, fun ⟨s, hs, hfs⟩ ↦ hfs ▸ hs.1⟩
      rcases hp : seg.parts with _ | ⟨a, as⟩
      · simp [Segmentation.firstPart, hp]
      · have hs := seg.parts_sum; rw [hp, List.sum_cons] at hs
        simp only [Segmentation.firstPart, hp, List.headD_cons]; omega
    · intro s₁ _ s₂ _ hne t ht₁ ht₂ x hx
      exact False.elim (hne ((Finset.mem_filter.mp (ht₁ hx)).2.symm.trans
        (Finset.mem_filter.mp (ht₂ hx)).2))
  change ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation (m + M) ↦ m ≤ seg.firstPart),
      ‖cylSegWavefn q γ b seg‖ ^ 2 ≤ _
  rw [hpart]
  have hslice : ∀ s ∈ Finset.Icc m (m + M),
      ∑ seg ∈ fiber s, ‖cylSegWavefn q γ b seg‖ ^ 2 ≤
        ‖cylWavefn q γ b₂‖ ^ 2 * Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) := by
    intro s hs
    obtain ⟨hsm, hsM⟩ := Finset.mem_Icc.mp hs
    have hs1 : 1 ≤ s := hm.trans hsm
    let c₁ : OrdPartition s := voidSegment b 0 s hsM
    let c₂ : OrdPartition (m + M - s) := voidSegment b s (m + M) le_rfl
    have hbij : ∑ seg ∈ fiber s, ‖cylSegWavefn q γ b seg‖ ^ 2 =
        ‖cylIrredWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₂‖ ^ 2 := by
      rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₂, Finset.mul_sum]
      symm
      refine Finset.sum_bij
        (fun tail _ ↦ ((Segmentation.single s hs1).append tail).cast (Nat.add_sub_of_le hsM))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Segmentation.firstPart, Segmentation.parts_single]⟩)
        (fun t₁ _ t₂ _ heq ↦ by
          have hp := congrArg Segmentation.parts heq
          simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
            List.singleton_append, List.cons.injEq, true_and] at hp
          exact Segmentation.ext hp)
        (fun seg hseg ↦ by
          have hfs := (Finset.mem_filter.mp hseg).2
          rcases hp : seg.parts with _ | ⟨a, as⟩
          · have hsum := seg.parts_sum; rw [hp, List.sum_nil] at hsum; omega
          · simp only [Segmentation.firstPart, hp, List.headD_cons] at hfs; subst hfs
            have hsum := seg.parts_sum; rw [hp, List.sum_cons] at hsum
            exact ⟨⟨as, fun x hx ↦ seg.parts_pos x (hp ▸ List.mem_cons_of_mem a hx), by omega⟩,
              Finset.mem_univ _, Segmentation.ext (by simp [Segmentation.parts_single, hp])⟩)
        fun tail _ ↦ by
          rw [← cylSegWavefn_single q γ hs1 c₁, ← norm_sq_cylSegWavefn_append hq γ c₁ c₂]
          have hb_cat : (bConcat c₁ c₂).cast (Nat.add_sub_of_le hsM) = b :=
            bConcat_voidSegment b hsM
          have hcast : ∀ {A B : ℕ} (h : A = B) (d : OrdPartition A) (sg : Segmentation A),
              ‖cylSegWavefn q γ d sg‖ ^ 2 = ‖cylSegWavefn q γ (d.cast h) (sg.cast h)‖ ^ 2 := by
            intro A B h d sg; subst h
            have hd0 : d.cast rfl = d := by ext i; rfl
            simp [hd0]
          rw [hcast (Nat.add_sub_of_le hsM), hb_cat]
    rw [hbij]
    have hirr : ‖cylIrredWavefn q γ c₁‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) := by
      refine (norm_sq_cylIrredWavefn_le_q_pred hq hs1 hγ c₁).trans (Real.exp_le_exp.mpr ?_)
      have hle : ((q * (m - 1) : ℕ) : ℝ) ≤ ((q * (s - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_left q (by omega))
      have heq : ((q * (m - 1) : ℕ) : ℝ) = (q : ℝ) * ((m : ℝ) - 1) := by
        push_cast [Nat.cast_sub hm]; ring
      nlinarith
    have hc₂_le : ‖cylWavefn q γ c₂‖ ^ 2 ≤ ‖cylWavefn q γ b₂‖ ^ 2 := by
      let b₂_left : OrdPartition (s - m) := voidSegment b₂ 0 (s - m) (by omega)
      have hc₂_eq : c₂ = (voidSegment b₂ (s - m) M le_rfl).cast (by omega) :=
        OrdPartition.ext (funext fun j ↦ by
          simp only [c₂, OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply]
          have hge_s : m ≤ (⟨s + j.1, by omega⟩ : Fin (m + M)).1 := by simp; omega
          rw [bConcat_apply_ge (0 : OrdPartition m) b₂ hge_s,
            zero_ordPartition_lastVal, zero_add]
          have hj_eq : (⟨s + j.1 - m, by omega⟩ : Fin M) = ⟨s - m + j.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hj_eq]
          rcases eq_or_lt_of_le hsm with rfl | hgt
          · simp only [Nat.sub_self, lt_irrefl, false_and, ↓reduceDIte, zero_add]
            have hc1 : 0 < m ∧ m ≤ m + M := ⟨by omega, hsM⟩
            simp only [hc1, and_self, ↓reduceDIte, Nat.sub_zero]
            rw [show b ⟨m - 1, by omega⟩ = 0 from
              bConcat_apply_lt (0 : OrdPartition m) b₂ (show (⟨m - 1, by omega⟩ :
                Fin (m + M)).1 < m by simp; omega), Nat.sub_zero]
          · have hc1 : 0 < s ∧ s ≤ m + M := ⟨by omega, hsM⟩
            have hc2 : 0 < s - m ∧ s - m ≤ M := ⟨by omega, by omega⟩
            simp only [hc1, hc2, and_self, ↓reduceDIte]
            have hge_p : m ≤ (⟨s - 1, by omega⟩ : Fin (m + M)).1 := by simp; omega
            rw [bConcat_apply_ge (0 : OrdPartition m) b₂ hge_p,
              zero_ordPartition_lastVal, zero_add]
            have hpred : (⟨s - 1 - m, by omega⟩ : Fin M) = ⟨s - m - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hpred])
      have hb₂_cat : (bConcat b₂_left c₂).cast (by omega) = b₂ := by
        have hv := bConcat_voidSegment b₂ (show s - m ≤ M by omega)
        refine OrdPartition.ext (funext fun k ↦ ?_)
        have hk := congrArg (fun p : OrdPartition M ↦ p k) hv
        simp only [OrdPartition.cast_apply] at hk ⊢
        by_cases hlt : k.1 < s - m
        · rw [bConcat_apply_lt _ _ (by simpa using hlt)]
          rw [bConcat_apply_lt _ _ (by simpa using hlt)] at hk
          exact hk
        · have hge := not_lt.mp hlt
          rw [bConcat_apply_ge _ _ (by simpa using hge), hc₂_eq]
          rw [bConcat_apply_ge _ _ (by simpa using hge)] at hk
          simp only [OrdPartition.cast_apply, Fin.val_cast]
          simpa using hk
      rw [← hb₂_cat, norm_sq_cylWavefn_cast]
      exact norm_sq_cylWavefn_bConcat_ge_right hq γ b₂_left c₂
    calc ‖cylIrredWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₂‖ ^ 2
        ≤ Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) * ‖cylWavefn q γ b₂‖ ^ 2 :=
          mul_le_mul hirr hc₂_le (sq_nonneg _) (Real.exp_pos _).le
      _ = ‖cylWavefn q γ b₂‖ ^ 2 * Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) :=
          mul_comm _ _
  calc ∑ s ∈ Finset.Icc m (m + M), ∑ seg ∈ fiber s, ‖cylSegWavefn q γ b seg‖ ^ 2
      ≤ ∑ _s ∈ Finset.Icc m (m + M),
          ‖cylWavefn q γ b₂‖ ^ 2 * Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) :=
        Finset.sum_le_sum hslice
    _ = ((M + 1 : ℝ) * ‖cylWavefn q γ b₂‖ ^ 2) *
          Real.exp (-cylDecayRate q γ * (q : ℝ) * ((m : ℝ) - 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, show m + M + 1 - m = M + 1 by omega, nsmul_eq_mul]
        push_cast; ring

private lemma seriesRadius_ge_of_exp_decay {a : ℕ → ℝ} {c K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ n, 1 ≤ n → |a n| ≤ K * Real.exp (-c * ((n : ℝ) - 1))) :
    ENNReal.ofReal (Real.exp c) ≤ seriesRadius a := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
  have ht_lt : (t : ℝ) < Real.exp c := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos c)] at ht
  let q0 : ℝ := (t : ℝ) * Real.exp (-c)
  have hq0_nonneg : 0 ≤ q0 := by positivity
  have hq0_lt : q0 < 1 := by
    dsimp [q0]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos c)]; exact ht_lt
  refine ((summable_geometric_of_lt_one hq0_nonneg hq0_lt).mul_left
    (K * Real.exp c)).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs with hn
  · positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    calc |a n| * (t : ℝ) ^ n
        ≤ K * Real.exp (-c * ((n : ℝ) - 1)) * (t : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (ha n hn1) (pow_nonneg t.2 n)
      _ = K * Real.exp c * q0 ^ n := by
          dsimp [q0]; rw [mul_pow, ← Real.exp_nat_mul]
          have hexp : -c * ((n : ℝ) - 1) = c + (n : ℝ) * (-c) := by ring
          rw [hexp, Real.exp_add]; ring

/-- Radius of convergence bound `exp(C_q(γ) q) ≤ seriesRadius (laughlinIrredSeq q γ)`
(`FQHS_as_MPS_Arxiv.tex`, line 2172). -/
theorem seriesRadius_laughlinIrredSeq_ge {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ENNReal.ofReal (Real.exp (cylDecayRate q γ * (q : ℝ))) ≤
      seriesRadius (laughlinIrredSeq q γ) :=
  seriesRadius_ge_of_exp_decay zero_le_one fun n hn ↦ by
    rw [abs_of_nonneg (laughlinIrredSeq_nonneg q γ n), one_mul]
    simpa [neg_mul] using laughlinIrredSeq_le hq hγ hn

/-- Radius of convergence bound `exp(C_q(γ) q) ≤ seriesRadius (rightBoundarySourceSeq q γ b₂)`
(`FQHS_as_MPS_Arxiv.tex`, line 2172). -/
theorem seriesRadius_rightBoundarySourceSeq_ge {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) :
    ENNReal.ofReal (Real.exp (cylDecayRate q γ * (q : ℝ))) ≤
      seriesRadius (rightBoundarySourceSeq q γ b₂) :=
  seriesRadius_ge_of_exp_decay (K := (M + 1 : ℝ) * ‖cylWavefn q γ b₂‖ ^ 2) (by positivity)
    fun m hm ↦ by
      rw [abs_of_nonneg (rightBoundarySourceSeq_nonneg q γ b₂ m)]
      simpa [neg_mul] using rightBoundarySourceSeq_le hq hγ b₂ hm

/-- Radius bound `exp(C_q(γ) q) ≤ seriesRadius (fun n ↦ if M < n then ‖Ψ̂_{b,n}‖² else 0)` for the
literal irreducible sequence `β_n = ‖Ψ̂_{b,n}‖²` (`FQHS_as_MPS_Arxiv.tex`, line 2171--2172). -/
theorem seriesRadius_irred_rightBoundaryVoid_ge {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) :
    ENNReal.ofReal (Real.exp (cylDecayRate q γ * (q : ℝ))) ≤
      seriesRadius (fun n ↦
        if h : M < n then ‖cylIrredWavefn q γ (rightBoundaryVoid b₂ n h.le)‖ ^ 2 else 0) :=
  seriesRadius_ge_of_exp_decay zero_le_one fun n hn ↦ by
    split_ifs with h
    · rw [abs_of_nonneg (sq_nonneg _), one_mul]
      refine (norm_sq_cylIrredWavefn_le_q_pred hq hn hγ _).trans_eq ?_
      congr 1; push_cast [Nat.cast_sub hn]; ring
    · rw [abs_zero]; positivity

end RenewalEquations

/-! ### 2. Strict Positivity of `α₂`, Fekete Limit, Sandwich, and Exponential Convergence -/

section FeketeAndAsymptotics

private lemma monomialSymm_two_zero_eq_one :
    monomialSymm 2 ℂ (0 : OrdPartition 2) = 1 := by
  have h := occFact_smul_monomialSymm 2 ℂ (0 : OrdPartition 2)
  have hocc : (0 : OrdPartition 2).occFact = 2 := by
    have hle : ∀ i : Fin 2, (0 : OrdPartition 2) i ≤ 0 := fun _ ↦ le_rfl
    rw [(0 : OrdPartition 2).occFact_eq_prod_of_le hle, Finset.prod_range_one]
    have hcard : (0 : OrdPartition 2).occ 0 = 2 := by decide
    rw [hcard]; rfl
  have hsum : (∑ σ : Equiv.Perm (Fin 2),
      ∏ j : Fin 2, (MvPolynomial.X (σ j) : MvPolynomial (Fin 2) ℂ) ^ (0 : OrdPartition 2) j) =
      (2 : ℂ) • (1 : MvPolynomial (Fin 2) ℂ) := by
    simp [Fintype.card_perm, Algebra.smul_def, map_ofNat]
  rw [hocc, hsum] at h
  exact smul_right_injective (MvPolynomial (Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h

/-- For `2 ≤ q`, the second Laughlin irreducible weight `α₂ = ‖Ψ̂_{0,2}‖²` is strictly positive
(`FQHS_as_MPS_Arxiv.tex`, line 2183). -/
theorem laughlinIrredSeq_two_pos {q : ℕ} (hq : 2 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    0 < laughlinIrredSeq q γ 2 := by
  rw [laughlinIrredSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  by_contra! hle
  have hzero := le_antisymm hle
    (by rw [irredCoeffSqSum_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [irredCoeffSqSum_def] at hzero
  have hall_zero : ∀ lam : { lam : OrdPartition 2 //
      lam ⪯ rootPart q 2 0 ∧ isIrreducible q 0 lam }, wCoeff q 0 lam.1 = 0 := fun lam ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ by positivity)).mp hzero
      lam (Finset.mem_univ lam)
    have hocc_pos : (0 : ℝ) < (lam.1.occFact : ℝ) := Nat.cast_pos.mpr lam.1.occFact_pos
    rw [div_eq_zero_iff] at hterm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hterm.resolve_right hocc_pos.ne')).resolve_left (Real.exp_pos _).ne'))
  have hvand := congrArg (MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ))
    (monomialSymm_mul_vandermonde_eq_mps_partitions q 2 0)
  rw [map_mul, monomialSymm_two_zero_eq_one, map_one, one_mul] at hvand
  have hlhs : MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ)
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
        ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) - MvPolynomial.X j) ^ q) =
      (-1 : ℂ) ^ q := by
    rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by ext j; fin_cases j <;> decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by ext j; fin_cases j <;> decide,
      Finset.prod_singleton, Finset.prod_empty, mul_one]
    simp [show (1 : ℂ) - 2 = -1 by ring]
  let rPart : { lam : OrdPartition 2 // lam ⪯ rootPart q 2 0 } := ⟨rootPart q 2 0, domLE_refl _⟩
  have hother : ∀ lam : { lam : OrdPartition 2 // lam ⪯ rootPart q 2 0 },
      lam ≠ rPart → wCoeff q 0 lam.1 = 0 := fun lam hne ↦ hall_zero ⟨lam.1, lam.2, fun s hren ↦ by
    obtain rfl : s = 1 := by have := hren.1; have := hren.2.1; omega
    have hpre := (hasRenewalAt_iff_prefixSum_eq lam.2 le_rfl (by decide : 1 < 2)).mp hren
    rw [show (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} by ext j; fin_cases j <;> simp,
      Finset.sum_singleton, Finset.sum_singleton] at hpre
    have h0 : lam.1 0 = 0 := by simpa [rootPart_apply] using hpre
    have hwt : lam.1 0 + lam.1 1 = q := by
      simpa [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply] using lam.2.1
    exact hne (Subtype.ext (OrdPartition.ext (funext fun i ↦ by
      fin_cases i <;> [exact h0; (change lam.1 1 = q * 1 + 0; omega)])))⟩
  rw [hlhs, map_smul, map_sum, Finset.sum_eq_single rPart
    (fun lam _ hne ↦ by simp [hother lam hne]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hvand
  have huniv_perm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0
    · left; refine Equiv.ext fun i ↦ Fin.ext ?_
      fin_cases i
      · exact h0
      · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
        change (σ 1).1 = 1; omega
    · right; refine Equiv.ext fun i ↦ Fin.ext ?_
      fin_cases i
      · exact h0
      · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
        change (σ 1).1 = 0; omega
  have hrhs : (-1 : ℂ) ^ (q * (2 * (2 - 1) / 2)) •
      (MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ))
        ((wCoeff q 0 rPart.1 / (rPart.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin 2), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
            ∏ j : Fin 2, (MvPolynomial.X (σ j) : MvPolynomial (Fin 2) ℂ) ^ rPart.1 j) =
      (-1 : ℂ) ^ q * ((2 : ℂ) ^ q + (-1 : ℂ) ^ q) := by
    have hocc : (rootPart q 2 0).occFact = 1 :=
      (rootPart q 2 0).occFact_eq_one_of_strictMono (rootPart_strictMono (by omega) 0)
    dsimp only [rPart]
    simp only [map_smul, smul_eq_mul, wCoeff_rootPart, hocc, Nat.cast_one, div_one,
      one_mul, huniv_perm2,
      Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    simp [Fin.prod_univ_two, rootPart_apply,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  rw [hrhs] at hvand
  have h1 : (1 : ℂ) = (2 : ℂ) ^ q + (-1 : ℂ) ^ q :=
    mul_left_cancel₀ (pow_ne_zero q (by norm_num : (-1 : ℂ) ≠ 0))
      (by linear_combination hvand)
  have hre := congrArg Complex.re h1
  simp only [Complex.one_re, Complex.add_re] at hre
  have h2pow : ((2 : ℂ) ^ q).re = (2 : ℝ) ^ q := by exact_mod_cast Complex.ofReal_re ((2 : ℝ) ^ q)
  have hm1 : -1 ≤ ((-1 : ℂ) ^ q).re := by
    rcases Nat.even_or_odd q with he | ho <;> [simp [he.neg_one_pow]; simp [ho.neg_one_pow]]
  have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  linarith

/-- Submultiplicativity of `n ↦ (‖Ψ_{0,n}‖²)⁻¹` (`1 ≤ q`). -/
theorem submultiplicative_inv_laughlinNormSq {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    Submultiplicative (fun n : ℕ ↦ (‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2)⁻¹) := by
  intro m n
  have hm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition m)‖ ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
  have hn_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
  rw [← mul_inv, inv_le_inv₀
    (lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)) (mul_pos hm_pos hn_pos)]
  simpa [bConcat_zero_zero] using norm_sq_cylWavefn_bConcat_ge_mul hq γ
    (0 : OrdPartition m) (0 : OrdPartition n)

/-- Canonical radius `r = lim_{N→∞} ‖Ψ_{0,N}‖^{-2/N}` of the cylinder Laughlin norm generating
series (`1 ≤ q`). -/
@[expose] def laughlinRadius {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] : ℝ :=
  (submultiplicative_inv_laughlinNormSq hq γ).lim

/-- Fekete convergence `(‖Ψ_{0,N}‖²)⁻¹ ^ (1/N) → laughlinRadius hq γ`. -/
theorem tendsto_inv_laughlinNormSq_rpow {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    Tendsto (fun N : ℕ ↦ (‖cylWavefn q γ (0 : OrdPartition N)‖ ^ 2)⁻¹ ^ (N : ℝ)⁻¹)
      atTop (𝓝 (laughlinRadius hq γ)) :=
  (submultiplicative_inv_laughlinNormSq hq γ).tendsto_lim fun _ ↦ by positivity

/-- For every `N ≥ 1`, `‖Ψ_{0,N}‖² ≤ (laughlinRadius hq γ)^{-N}` (when `0 < laughlinRadius`). -/
theorem laughlinRadius_le_inv_rpow {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hN : 1 ≤ N) :
    laughlinRadius hq γ ≤ (‖cylWavefn q γ (0 : OrdPartition N)‖ ^ 2)⁻¹ ^ (N : ℝ)⁻¹ :=
  (submultiplicative_inv_laughlinNormSq hq γ).lim_le_rpow (fun _ ↦ by positivity) (by omega)

/-- Upper bound `laughlinRadius hq γ ≤ 1` (`1 ≤ q`). -/
theorem laughlinRadius_le_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    laughlinRadius hq γ ≤ 1 := by
  refine (laughlinRadius_le_inv_rpow hq γ le_rfl).trans ?_
  have h1 := one_le_norm_sq_cylWavefn hq γ (0 : OrdPartition 1)
  simp only [Nat.cast_one, inv_one, Real.rpow_one]
  exact inv_le_one_of_one_le₀ h1

/-- Lower bound `1 / 2 ≤ laughlinRadius hq γ` and exact equality
`ENNReal.ofReal (laughlinRadius hq γ) = seriesRadius (laughlinNormSeq q γ)` under `0 < C_q(γ)`. -/
theorem laughlinRadius_ge_half_and_eq_seriesRadius {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    (1 / 2 : ℝ) ≤ laughlinRadius hq γ ∧
      ENNReal.ofReal (laughlinRadius hq γ) = seriesRadius (laughlinNormSeq q γ) := by
  have hC := isDiscreteRenewalSeq_laughlinNormSeq hq γ
  have hα_nn : ∀ n, 1 ≤ n → 0 ≤ laughlinIrredSeq q γ n := fun n _ ↦ laughlinIrredSeq_nonneg q γ n
  have hRα := seriesRadius_laughlinIrredSeq_ge hq hγ
  have hexp_gt1 : (1 : ℝ) < Real.exp (cylDecayRate q γ * (q : ℝ)) :=
    Real.one_lt_exp_iff.mpr (mul_pos hγ (by exact_mod_cast hq))
  let t₁ : ℝ := 1 / 2
  have ht₁_pos : 0 < t₁ := by norm_num
  have ht₁_lt1 : t₁ < 1 := by norm_num
  have ht₁_rad : ENNReal.ofReal t₁ < seriesRadius (laughlinIrredSeq q γ) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (ht₁_lt1.trans hexp_gt1) |>.trans_le hRα
  have hα_t₁ : renewalSumReal (laughlinIrredSeq q γ) t₁ < 1 := by
    let q0 : ℝ := t₁ * Real.exp (-cylDecayRate q γ * (q : ℝ))
    have hq0_nn : 0 ≤ q0 := by positivity
    have hexp_lt1 : Real.exp (-cylDecayRate q γ * (q : ℝ)) < 1 := by
      have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      exact Real.exp_lt_one_iff.mpr (by nlinarith)
    have hq0_strict : q0 < 1 := by dsimp [q0, t₁]; linarith
    have hdom : Summable fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else t₁ * q0 ^ (n - 1) := by
      have hs : Summable fun m : ℕ ↦ t₁ * q0 ^ m :=
        (summable_geometric_of_lt_one hq0_nn hq0_strict).mul_left t₁
      rw [← summable_nat_add_iff 1]
      exact hs.congr fun m ↦ by simp
    have hle_sum : renewalSumReal (laughlinIrredSeq q γ) t₁ ≤
        ∑' m : ℕ, t₁ * q0 ^ m := by
      rw [renewalSumReal_def]
      have hsL := summable_renewalSumReal_of_lt_seriesRadius (a := laughlinIrredSeq q γ)
        (by rwa [abs_of_nonneg ht₁_pos.le])
      have h1 : (∑' n : ℕ, if n = 0 then 0 else laughlinIrredSeq q γ n * t₁ ^ n) ≤
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else t₁ * q0 ^ (n - 1) :=
        hsL.tsum_le_tsum (fun n ↦ by
          split_ifs with hn
          · exact le_rfl
          · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
            calc laughlinIrredSeq q γ n * t₁ ^ n
                ≤ Real.exp (-cylDecayRate q γ * (q : ℝ) * ((n : ℝ) - 1)) * t₁ ^ n :=
                  mul_le_mul_of_nonneg_right (laughlinIrredSeq_le hq hγ hn1)
                    (pow_nonneg ht₁_pos.le n)
              _ = t₁ * q0 ^ (n - 1) := by
                  dsimp [q0]; rw [mul_pow, ← Real.exp_nat_mul]
                  have hpow : t₁ * t₁ ^ (n - 1) = t₁ ^ n := by
                    conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
                  push_cast [Nat.cast_sub hn1]
                  have hexp : ((n : ℝ) - 1) * (-cylDecayRate q γ * (q : ℝ)) =
                      -cylDecayRate q γ * (q : ℝ) * ((n : ℝ) - 1) := by ring
                  rw [hexp, ← mul_assoc, hpow, mul_comm]) hdom
      have hshift := hdom.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel] at hshift
      exact h1.trans_eq hshift.symm
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0_nn hq0_strict] at hle_sum
    have hlt_one : t₁ * (1 - q0)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (sub_pos.mpr hq0_strict)]
      dsimp [q0, t₁]; linarith
    exact hle_sum.trans_lt hlt_one
  have hsum_t₁ := summable_seqC_of_renewalSumReal_lt_one hα_nn hα_nn hC ht₁_pos.le
    ht₁_rad ht₁_rad hα_t₁
  have hr_ge_t₁ : t₁ ≤ laughlinRadius hq γ := by
    by_contra! hlt
    have hs_gt : laughlinRadius hq γ < (laughlinRadius hq γ + t₁) / 2 :=
      left_lt_add_div_two.mpr hlt
    have hs_lt : (laughlinRadius hq γ + t₁) / 2 < t₁ :=
      add_div_two_lt_right.mpr hlt
    have hs_pos : 0 < (laughlinRadius hq γ + t₁) / 2 := by
      have hr_nn : 0 ≤ laughlinRadius hq γ :=
        ge_of_tendsto' (tendsto_inv_laughlinNormSq_rpow hq γ)
          fun _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _
      exact div_pos (add_pos_of_nonneg_of_pos hr_nn ht₁_pos) zero_lt_two
    have hev := (tendsto_inv_laughlinNormSq_rpow hq γ).eventually (gt_mem_nhds hs_gt)
    have hev1 : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ if n = 0 then 0 else laughlinNormSeq q γ n * t₁ ^ n := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), laughlinNormSeq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 :=
        lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hle_p : ((‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2)⁻¹ ^ (n : ℝ)⁻¹) ^ (n : ℝ) ≤
          ((laughlinRadius hq γ + t₁) / 2) ^ (n : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn.le hn_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hle_p
      have hst : ((laughlinRadius hq γ + t₁) / 2) ^ n ≤ t₁ ^ n :=
        pow_le_pow_left₀ hs_pos.le hs_lt.le n
      have hinv : (‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2)⁻¹ ≤ t₁ ^ n := hle_p.trans hst
      exact (mul_inv_cancel₀ hnorm_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hinv hnorm_pos.le)
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hsum_t₁.tendsto_atTop_zero hev1)
      (by norm_num)
  have hr_pos : 0 < laughlinRadius hq γ := ht₁_pos.trans_le hr_ge_t₁
  refine ⟨hr_ge_t₁, le_antisymm ?_ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
    have ht_lt : (t : ℝ) < laughlinRadius hq γ := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr_pos] at ht
    let q1 : ℝ := (t : ℝ) / laughlinRadius hq γ
    have hq1_nn : 0 ≤ q1 := div_nonneg t.2 hr_pos.le
    have hq1_lt : q1 < 1 := (div_lt_one hr_pos).mpr ht_lt
    refine (summable_geometric_of_lt_one hq1_nn hq1_lt).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs with hn
    · positivity
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hle := Real.rpow_le_rpow hr_pos.le (laughlinRadius_le_inv_rpow hq γ hn1) hn_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hle
      have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 :=
        lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
      have hbound : ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 ≤ (laughlinRadius hq γ) ^ (-(n : ℤ)) :=
        by
          rw [zpow_neg, zpow_natCast, ← inv_inv (‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2)]
          exact (inv_le_inv₀ (inv_pos.mpr hnorm_pos) (pow_pos hr_pos n)).mpr hle
      rw [laughlinNormSeq, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), abs_of_nonneg hnorm_pos.le]
      calc ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 * (t : ℝ) ^ n
          ≤ (laughlinRadius hq γ)⁻¹ ^ n * (t : ℝ) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg t.2 n)
            simpa [zpow_neg, zpow_natCast, inv_pow] using hbound
        _ = q1 ^ n := by dsimp [q1]; rw [div_eq_mul_inv, mul_pow, mul_comm]
  · by_contra! hgt
    obtain ⟨t, hrt, htR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
    rw [← ENNReal.ofReal_coe_nnreal] at hrt
    have ht_pos : 0 < (t : ℝ) := by
      by_contra! hle0
      rw [ENNReal.ofReal_of_nonpos hle0] at hrt
      exact not_lt_of_ge zero_le ((ENNReal.ofReal_pos.mpr hr_pos).trans hrt)
    have ht_gt : laughlinRadius hq γ < (t : ℝ) := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp hrt
    have hs := summable_abs_mul_pow_of_lt_seriesRadius t.2
      (by simpa [ENNReal.ofReal_coe_nnreal] using htR)
    have hev := (tendsto_inv_laughlinNormSq_rpow hq γ).eventually (gt_mem_nhds ht_gt)
    have hev1 : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ if n = 0 then 0 else |laughlinNormSeq q γ n| * (t : ℝ) ^ n := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition n)‖ ^ 2 :=
        lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hle_p := Real.rpow_le_rpow (by positivity) hn.le hn_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hle_p
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), laughlinNormSeq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        abs_of_nonneg hnorm_pos.le]
      exact (mul_inv_cancel₀ hnorm_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hle_p hnorm_pos.le)
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero hev1)
      (by norm_num)

/-- Strict positivity `0 < laughlinRadius hq γ` and exact equality
`ENNReal.ofReal (laughlinRadius hq γ) = seriesRadius (laughlinNormSeq q γ)` under `0 < C_q(γ)`. -/
theorem laughlinRadius_pos_and_eq_seriesRadius {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    0 < laughlinRadius hq γ ∧
      ENNReal.ofReal (laughlinRadius hq γ) = seriesRadius (laughlinNormSeq q γ) := by
  obtain ⟨hge, heq⟩ := laughlinRadius_ge_half_and_eq_seriesRadius hq hγ
  exact ⟨lt_of_lt_of_le (by norm_num) hge, heq⟩

/-- For `2 ≤ q`, `laughlinRadius < 1` (equivalently `r⁻¹ > 1` and `-ln r > 0`,
`FQHS_as_MPS_Arxiv.tex`, line 2183). -/
theorem laughlinRadius_lt_one {q : ℕ} (hq : 2 ≤ q) (γ : ℝ) [Fact (0 < γ)] :
    laughlinRadius (by omega : 1 ≤ q) γ < 1 := by
  have hq1 : 1 ≤ q := by omega
  have h2 := laughlinRadius_le_inv_rpow hq1 γ (by decide : 1 ≤ 2)
  have hnorm2 : 1 + laughlinIrredSeq q γ 2 = ‖cylWavefn q γ (0 : OrdPartition 2)‖ ^ 2 := by
    have hrec := isDiscreteRenewalSeq_laughlinNormSeq hq1 γ 2 (by decide)
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, laughlinIrredSeq_one hq1 γ, one_mul] at hrec
    have hn1 : laughlinNormSeq q γ 1 = 1 := by
      have h1 := isDiscreteRenewalSeq_laughlinNormSeq hq1 γ 1 le_rfl
      simpa [laughlinIrredSeq_one hq1 γ] using h1
    rw [hn1] at hrec
    simpa [laughlinNormSeq] using hrec.symm
  have hgt1 : 1 < ‖cylWavefn q γ (0 : OrdPartition 2)‖ ^ 2 := by
    linarith [laughlinIrredSeq_two_pos hq γ]
  have hinv_lt : (‖cylWavefn q γ (0 : OrdPartition 2)‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  have hrpow_lt : (‖cylWavefn q γ (0 : OrdPartition 2)‖ ^ 2)⁻¹ ^ (2 : ℝ)⁻¹ < 1 :=
    Real.rpow_lt_one (by positivity) hinv_lt (by norm_num)
  exact h2.trans_lt (by simpa using hrpow_lt)

/-- Pure Laughlin Fekete log-norm limit (`eq:pressure` repaired): for `1 ≤ q` and `0 < C_q(γ)`,
`(ln ‖Ψ_{0,N}‖²) / N → -ln (laughlinRadius hq γ) = sup_{N ≥ 1} (ln ‖Ψ_{0,N}‖²) / N`. -/
theorem tendsto_log_laughlinNorm_div {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    let r := laughlinRadius hq γ
    Tendsto (fun N : ℕ ↦ Real.log (‖cylWavefn q γ (0 : OrdPartition N)‖ ^ 2) / (N : ℝ))
        atTop (𝓝 (-Real.log r)) ∧
      -Real.log r =
        ⨆ N : { N : ℕ // 1 ≤ N },
          Real.log (‖cylWavefn q γ (0 : OrdPartition N.1)‖ ^ 2) / (N.1 : ℝ) := by
  intro r
  obtain ⟨hr_pos, _⟩ := laughlinRadius_pos_and_eq_seriesRadius hq hγ
  have hcont := (Real.continuousAt_log hr_pos.ne').tendsto.comp
    (tendsto_inv_laughlinNormSq_rpow hq γ)
  have hneg := hcont.neg
  have htend : Tendsto (fun N : ℕ ↦
      Real.log (‖cylWavefn q γ (0 : OrdPartition N)‖ ^ 2) / (N : ℝ)) atTop (𝓝 (-Real.log r)) := by
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition N)‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
    rw [Function.comp_apply, Real.log_rpow (inv_pos.mpr hnorm_pos), Real.log_inv]
    ring
  refine ⟨htend, ?_⟩
  have : Nonempty { N : ℕ // 1 ≤ N } := ⟨⟨1, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun N : { N : ℕ // 1 ≤ N } ↦
      Real.log (‖cylWavefn q γ (0 : OrdPartition N.1)‖ ^ 2) / (N.1 : ℝ)) := by
    refine ⟨-Real.log r, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hle := laughlinRadius_le_inv_rpow hq γ N.2
    have hlog := Real.log_le_log hr_pos hle
    have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition N.1)‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
    rw [Real.log_rpow (inv_pos.mpr hnorm_pos), Real.log_inv] at hlog
    dsimp only [r]
    rw [div_eq_inv_mul]; linarith
  refine le_antisymm ?_ (ciSup_le fun N ↦ ?_)
  · refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact le_ciSup hbdd ⟨N, hN⟩
  · have hle := laughlinRadius_le_inv_rpow hq γ N.2
    have hlog := Real.log_le_log hr_pos hle
    have hnorm_pos : 0 < ‖cylWavefn q γ (0 : OrdPartition N.1)‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
    rw [Real.log_rpow (inv_pos.mpr hnorm_pos), Real.log_inv] at hlog
    dsimp only [r]
    rw [div_eq_inv_mul]; linarith

/-- Unconditional two-sided norm-square sandwich (`FQHS_as_MPS_Arxiv.tex`, line 2183) for all
`1 ≤ q`, `0 < C_q(γ)`, and `N ≥ M`:
`‖Ψ_{0,N-M}‖² ‖Ψ_{b₂,M}‖² ≤ ‖Ψ_{b,N}‖² ≤
  (1 + e^{-C_q(γ) q} / (1 - e^{-C_q(γ) q})²) ‖Ψ_{b₂,M}‖² ‖Ψ_{0,N-M}‖²`. -/
theorem norm_sq_rightBoundaryVoid_sandwich {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M N : ℕ} (b₂ : OrdPartition M) (hMN : M ≤ N) :
    let r₀ := Real.exp (-cylDecayRate q γ * (q : ℝ))
    ‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2 * ‖cylWavefn q γ b₂‖ ^ 2 ≤
        ‖cylWavefn q γ (rightBoundaryVoid b₂ N hMN)‖ ^ 2 ∧
      ‖cylWavefn q γ (rightBoundaryVoid b₂ N hMN)‖ ^ 2 ≤
        (1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2 *
          ‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2 := by
  classical
  intro r₀
  rw [rightBoundaryVoid, norm_sq_cylWavefn_cast]
  refine ⟨norm_sq_cylWavefn_bConcat_ge_mul hq γ _ b₂, ?_⟩
  let N₁ := N - M
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast hq
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  rcases Nat.eq_zero_or_pos N₁ with hN₁0 | hN₁
  · have hb : bConcat (0 : OrdPartition N₁) b₂ = b₂.cast (by omega) :=
      OrdPartition.ext (funext fun k ↦ by
        have hge : N₁ ≤ k.1 := by omega
        rw [bConcat_apply_ge (0 : OrdPartition N₁) b₂ hge, zero_ordPartition_lastVal, zero_add,
          OrdPartition.cast_apply]
        exact congrArg b₂ (Fin.ext (by simp [hN₁0])))
    rw [hb, norm_sq_cylWavefn_cast]
    have h1 := one_le_norm_sq_cylWavefn hq γ (0 : OrdPartition N₁)
    have hnonneg : 0 ≤ r₀ / (1 - r₀) ^ 2 := by positivity
    calc ‖cylWavefn q γ b₂‖ ^ 2
        = 1 * ‖cylWavefn q γ b₂‖ ^ 2 * 1 := by ring
      _ ≤ (1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2 *
            ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) h1
            zero_le_one (by positivity)
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have hb : bConcat (0 : OrdPartition N₁) b₂ =
          (0 : OrdPartition N₁).cast (Nat.add_zero N₁).symm :=
        OrdPartition.ext (funext fun k ↦ by
          rw [bConcat_apply_lt _ _ k.isLt, OrdPartition.cast_apply]; rfl)
      rw [hb, norm_sq_cylWavefn_cast]
      have h1 := one_le_norm_sq_cylWavefn hq γ b₂
      have hnonneg : 0 ≤ r₀ / (1 - r₀) ^ 2 := by positivity
      calc ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2
          = 1 * 1 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 := by ring
        _ ≤ (1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2 *
              ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h1 zero_le_one (by positivity))
              (sq_nonneg _)
    · let b := bConcat (0 : OrdPartition N₁) b₂
      let K := N₁ + M
      have hidx : N₁ < K := by omega
      change ‖cylWavefn q γ b‖ ^ 2 ≤ _
      rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ b,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun seg : Segmentation K ↦ seg.hasBoundaryAt N₁)]
      have hbdry : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation K ↦ seg.hasBoundaryAt N₁),
            ‖cylSegWavefn q γ b seg‖ ^ 2 =
          ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 * ‖cylWavefn q γ b₂‖ ^ 2 := by
        rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ (0 : OrdPartition N₁),
          norm_sq_cylWavefn_eq_sum_segWavefn hq γ b₂, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_product',
          ← norm_sq_cylSegWavefn_append hq γ (0 : OrdPartition N₁) b₂]
        symm
        refine Finset.sum_bij (fun p _ ↦ p.1.append p.2)
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by omega, p.1, p.2.cast (Nat.add_sub_cancel_left N₁ M).symm, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Segmentation.append_injective h)
          (fun seg hseg ↦ by
            obtain ⟨_, s₁, s₂, hp⟩ := (Finset.mem_filter.mp hseg).2
            exact ⟨(s₁, s₂.cast (Nat.add_sub_cancel_left N₁ M)),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Segmentation.ext hp.symm⟩)
          fun _ _ ↦ rfl
      rw [hbdry]
      suffices hcross : ∑ seg ∈ Finset.univ.filter
            (fun seg : Segmentation K ↦ ¬ seg.hasBoundaryAt N₁), ‖cylSegWavefn q γ b seg‖ ^ 2 ≤
          (r₀ / (1 - r₀) ^ 2) *
            (‖cylWavefn q γ b₂‖ ^ 2 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2) by
        calc ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 * ‖cylWavefn q γ b₂‖ ^ 2 +
              ∑ seg ∈ Finset.univ.filter
                (fun seg : Segmentation K ↦ ¬ seg.hasBoundaryAt N₁),
                ‖cylSegWavefn q γ b seg‖ ^ 2
            ≤ ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 * ‖cylWavefn q γ b₂‖ ^ 2 +
                (r₀ / (1 - r₀) ^ 2) *
                  (‖cylWavefn q γ b₂‖ ^ 2 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2) :=
              add_le_add le_rfl hcross
          _ = (1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2 *
                ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 := by ring
      let _ : Fintype (MonomerSplit K N₁) :=
        Fintype.ofEquiv (Segmentation K) (monomerSplitEquiv hidx).symm
      have hbij : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation K ↦ ¬ seg.hasBoundaryAt N₁),
            ‖cylSegWavefn q γ b seg‖ ^ 2 =
          ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit K N₁ ↦ sp.M₁ < N₁),
            ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun sp _ ↦ sp.toSeg)
          (fun sp hsp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [sp.hasBoundaryAt_toSeg_iff hidx]; exact (Finset.mem_filter.mp hsp).2.ne⟩)
          (fun _ _ _ _ h ↦ MonomerSplit.toSeg_injective h)
          (fun seg hseg ↦ by
            let sp := (seg.locateMonomer hidx).1
            have hto : sp.toSeg = seg := (seg.locateMonomer hidx).2
            have hnb := (Finset.mem_filter.mp hseg).2
            rw [← hto, sp.hasBoundaryAt_toSeg_iff hidx] at hnb
            exact ⟨sp, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne sp.le_idx hnb⟩, hto⟩)
          fun _ _ ↦ rfl
      rw [hbij]
      let dom := (Finset.range (K + 1)).sigma fun k ↦ Finset.Ico (N₁ - k) N₁
      let fiber (p : Σ _ : ℕ, ℕ) : Finset (MonomerSplit K N₁) :=
        Finset.univ.filter fun sp ↦ sp.M₂ - 1 = p.1 ∧ sp.M₁ = p.2
      have hpart : ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit K N₁ ↦ sp.M₁ < N₁),
            ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
          ∑ p ∈ dom, ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext sp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Sigma.exists, dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, fiber]
          exact ⟨fun hlt ↦ ⟨sp.M₂ - 1, sp.M₁,
            ⟨by have := sp.sum_eq; have := sp.M₂_pos; omega,
             by have := sp.idx_lt; omega, hlt⟩, rfl, rfl⟩,
            fun ⟨_, _, ⟨_, _, hm₁⟩, _, rfl⟩ ↦ hm₁⟩
        · intro p₁ _ p₂ _ hne s hs₁ hs₂ x hx
          obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp (hs₁ hx)
          obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp (hs₂ hx)
          exact False.elim (hne (Sigma.ext (h1a.symm.trans h2a) (heq_of_eq (h1b.symm.trans h2b))))
      have hslice : ∀ p ∈ dom,
          ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 ≤
            r₀ ^ p.1 * (‖cylWavefn q γ b₂‖ ^ 2 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2) := by
        intro p hp
        by_cases hne_f : (fiber p).Nonempty
        · obtain ⟨sp₀, hsp₀⟩ := hne_f
          obtain ⟨_, hk₀, hm₁₀⟩ := Finset.mem_filter.mp hsp₀
          set k := p.1; set m₁ := p.2; set m₂ := k + 1
          have hm₂_0 : sp₀.M₂ = m₂ := by have := sp₀.M₂_pos; omega
          have hm₁_lt : m₁ < N₁ := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).2).2
          have hN1_lt : N₁ < m₁ + m₂ := by have := sp₀.idx_lt; omega
          have hsum_le : m₁ + m₂ ≤ K := by have := sp₀.sum_eq; omega
          set m₃ := K - (m₁ + m₂)
          have hmsum : m₁ + m₂ + m₃ = K := by omega
          let c₁ : OrdPartition m₁ := voidSegment b 0 m₁ (by omega)
          let c₂ : OrdPartition m₂ :=
            (voidSegment b m₁ (m₁ + m₂) (by omega)).cast (Nat.add_sub_cancel_left m₁ m₂)
          let c₃ : OrdPartition m₃ :=
            (voidSegment b (m₁ + m₂) K le_rfl).cast (by omega)
          have hslice_eq : ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
              ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 *
                ‖cylWavefn q γ c₃‖ ^ 2 := by
            rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₁,
              norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₃, Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
            refine Finset.sum_bij
              (fun lr _ ↦
                { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                  le_idx := hm₁_lt.le, idx_lt := hN1_lt, leftSeg := lr.1, rightSeg := lr.2 })
              (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp [m₂, k], rfl⟩⟩)
              (fun lr₁ _ lr₂ _ h ↦ by
                cases lr₁; cases lr₂
                simp only [MonomerSplit.mk.injEq, heq_eq_eq, true_and] at h
                exact Prod.ext h.1 h.2)
              (fun sp hsp ↦ by
                obtain ⟨_, hk_eq, hm₁_eq⟩ := Finset.mem_filter.mp hsp
                have hm₂_eq : sp.M₂ = m₂ := by have := sp.M₂_pos; omega
                have hm₃_eq : sp.M₃ = m₃ := by have := sp.sum_eq; omega
                cases sp; dsimp only at hm₁_eq hm₂_eq hm₃_eq
                subst hm₁_eq; subst hm₂_eq; subst hm₃_eq
                exact ⟨⟨_, _⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
              fun lr _ ↦ by
                have hm := norm_sq_cylSegWavefn_monomerSplit hq hidx γ b
                  { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                    le_idx := hm₁_lt.le, idx_lt := hN1_lt, leftSeg := lr.1, rightSeg := lr.2 }
                dsimp only at hm; exact hm.symm
          rw [hslice_eq]
          have hc₁_zero : c₁ = 0 :=
            OrdPartition.ext (funext fun i ↦ by
              simp only [c₁, voidSegment_apply, lt_irrefl, false_and, ↓reduceDIte, zero_add,
                Nat.sub_zero]
              exact bConcat_apply_lt (0 : OrdPartition N₁) b₂
                (show (⟨i.1, by omega⟩ : Fin K).1 < N₁ from i.isLt.trans hm₁_lt))
          have hc₁_le : ‖cylWavefn q γ c₁‖ ^ 2 ≤ ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2 := by
            rw [hc₁_zero]
            have hcat : (bConcat (0 : OrdPartition m₁)
                (0 : OrdPartition (N₁ - m₁))).cast (Nat.add_sub_of_le hm₁_lt.le) =
                (0 : OrdPartition N₁) :=
              OrdPartition.ext (funext fun i ↦ by
                rw [OrdPartition.cast_apply, bConcat_zero_zero]; rfl)
            rw [← hcat, norm_sq_cylWavefn_cast]
            exact norm_sq_cylWavefn_bConcat_ge_left hq γ _ _
          have hc₃_le : ‖cylWavefn q γ c₃‖ ^ 2 ≤ ‖cylWavefn q γ b₂‖ ^ 2 := by
            let s' := m₁ + m₂ - N₁
            let b₂_l : OrdPartition s' := voidSegment b₂ 0 s' (by omega)
            have hc₃_eq : c₃ = (voidSegment b₂ s' M le_rfl).cast (by omega) :=
              OrdPartition.ext (funext fun j ↦ by
                simp only [c₃, OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply]
                have hge1 : N₁ ≤ (⟨m₁ + m₂ + j.1, by omega⟩ : Fin K).1 := by simp; omega
                rw [bConcat_apply_ge (0 : OrdPartition N₁) b₂ hge1,
                  zero_ordPartition_lastVal, zero_add]
                have hj_eq : (⟨m₁ + m₂ + j.1 - N₁, by omega⟩ : Fin M) = ⟨s' + j.1, by omega⟩ :=
                  Fin.ext (by simp [s']; omega)
                rw [hj_eq]
                have hc1 : 0 < m₁ + m₂ ∧ m₁ + m₂ ≤ N₁ + M := ⟨by omega, hsum_le⟩
                have hc2 : 0 < s' ∧ s' ≤ M := ⟨by omega, by omega⟩
                simp only [hc1, hc2, and_self, ↓reduceDIte]
                have hge2 : N₁ ≤ (⟨m₁ + m₂ - 1, by omega⟩ : Fin K).1 := by simp; omega
                rw [show b ⟨m₁ + m₂ - 1, _⟩ =
                    bConcat (0 : OrdPartition N₁) b₂ ⟨m₁ + m₂ - 1, _⟩ from rfl,
                  bConcat_apply_ge (0 : OrdPartition N₁) b₂ hge2,
                  zero_ordPartition_lastVal, zero_add]
                have hp_eq : (⟨m₁ + m₂ - 1 - N₁, by omega⟩ : Fin M) = ⟨s' - 1, by omega⟩ :=
                  Fin.ext (by simp [s']; omega)
                rw [hp_eq])
            have hlen_b2 : s' + m₃ = M := by omega
            have hb₂_cat : (bConcat b₂_l c₃).cast hlen_b2 = b₂ := by
              have hv := bConcat_voidSegment b₂ (show s' ≤ M by omega)
              refine OrdPartition.ext (funext fun i ↦ ?_)
              have hi := congrArg (fun p : OrdPartition M ↦ p i) hv
              simp only [OrdPartition.cast_apply] at hi ⊢
              by_cases hlt : i.1 < s'
              · rw [bConcat_apply_lt _ _ (by simpa using hlt)]
                rw [bConcat_apply_lt _ _ (by simpa using hlt)] at hi
                exact hi
              · have hge := not_lt.mp hlt
                rw [bConcat_apply_ge _ _ (by simpa using hge), hc₃_eq]
                rw [bConcat_apply_ge _ _ (by simpa using hge)] at hi
                simp only [OrdPartition.cast_apply, Fin.val_cast]
                simpa using hi
            calc ‖cylWavefn q γ c₃‖ ^ 2
                ≤ ‖cylWavefn q γ (bConcat b₂_l c₃)‖ ^ 2 :=
                  norm_sq_cylWavefn_bConcat_ge_right hq γ b₂_l c₃
              _ = ‖cylWavefn q γ ((bConcat b₂_l c₃).cast hlen_b2)‖ ^ 2 :=
                  (norm_sq_cylWavefn_cast q γ hlen_b2 _).symm
              _ = ‖cylWavefn q γ b₂‖ ^ 2 := by rw [hb₂_cat]
          have hirr := norm_sq_cylIrredWavefn_le_q_pred hq (by omega : 1 ≤ m₂) hγ c₂
          have hexp_eq : Real.exp (-cylDecayRate q γ * ((q * (m₂ - 1) : ℕ) : ℝ)) = r₀ ^ k := by
            simp only [m₂, Nat.add_sub_cancel, r₀, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp_eq] at hirr
          calc ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2
              = ‖cylIrredWavefn q γ c₂‖ ^ 2 * (‖cylWavefn q γ c₃‖ ^ 2 * ‖cylWavefn q γ c₁‖ ^ 2) :=
                by ring
            _ ≤ r₀ ^ k * (‖cylWavefn q γ b₂‖ ^ 2 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2) :=
                mul_le_mul hirr (mul_le_mul hc₃_le hc₁_le (sq_nonneg _) (sq_nonneg _))
                  (by positivity) (pow_nonneg hr₀_pos.le k)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
          positivity
      set P := ‖cylWavefn q γ b₂‖ ^ 2 * ‖cylWavefn q γ (0 : OrdPartition N₁)‖ ^ 2
      calc ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit K N₁ ↦ sp.M₁ < N₁),
              ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2
          ≤ ∑ p ∈ dom, r₀ ^ p.1 * P := hpart ▸ Finset.sum_le_sum hslice
        _ = ∑ k ∈ Finset.range (K + 1), ∑ _m₁ ∈ Finset.Ico (N₁ - k) N₁, r₀ ^ k * P := by
            rw [Finset.sum_sigma]
        _ ≤ ∑ k ∈ Finset.range (K + 1), (k : ℝ) * r₀ ^ k * P := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            have hcard : ((Finset.Ico (N₁ - k) N₁).card : ℝ) ≤ (k : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast (show N₁ - (N₁ - k) ≤ k by omega)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard (pow_nonneg hr₀_pos.le k)) (by positivity)
        _ = (∑ k ∈ Finset.range (K + 1), (k : ℝ) * r₀ ^ k) * P := by rw [Finset.sum_mul]
        _ ≤ r₀ / (1 - r₀) ^ 2 * P := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hid : ∀ n : ℕ, (1 - r₀) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r₀ ^ k =
                r₀ - r₀ ^ (n + 1) * (1 + (n : ℝ) * (1 - r₀)) := by
              intro n; induction n with
              | zero => simp
              | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
            rw [le_div_iff₀' (sq_pos_of_pos (sub_pos.mpr hr₀_lt)), hid K]
            have hnn : 0 ≤ r₀ ^ (K + 1) * (1 + (K : ℝ) * (1 - r₀)) :=
              mul_nonneg (pow_nonneg hr₀_pos.le _) (add_nonneg zero_le_one
                (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hr₀_lt.le)))
            linarith

/-- Independence of the asymptotic log-norm rate from `b₂` (`FQHS_as_MPS_Arxiv.tex`, line 2170):
`(ln ‖Ψ_{rightBoundaryVoid b₂ N, N}‖²) / N → -ln (laughlinRadius hq γ)`. -/
theorem tendsto_log_rightBoundaryVoid_div {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) :
    Tendsto (fun N : ℕ ↦
        if h : M ≤ N then Real.log (‖cylWavefn q γ (rightBoundaryVoid b₂ N h)‖ ^ 2) / (N : ℝ)
        else 0)
      atTop (𝓝 (-Real.log (laughlinRadius hq γ))) := by
  set L := -Real.log (laughlinRadius hq γ)
  have ht0 := (tendsto_log_laughlinNorm_div hq hγ).1
  -- Shift `N ↦ N - M`: `(log ‖Ψ_{0, N - M}‖²) / N → L`
  have ht_shift : Tendsto (fun N : ℕ ↦
      Real.log (‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2) / (N : ℝ)) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat M]
    have hrat : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + M : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + (M : ℝ) / (k : ℝ))) atTop
          (𝓝 ((1 : ℝ) / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk0]
    have hmul := ht0.mul hrat
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : (0 : OrdPartition (k + M - M)) =
        (0 : OrdPartition k).cast (Nat.add_sub_cancel k M).symm :=
      OrdPartition.ext (funext fun _ ↦ rfl)
    rw [hsub, norm_sq_cylWavefn_cast]; push_cast; field_simp [hk0]
  let r₀ := Real.exp (-cylDecayRate q γ * (q : ℝ))
  let C_lo := Real.log (‖cylWavefn q γ b₂‖ ^ 2)
  let C_hi := Real.log ((1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2)
  have hlo : Tendsto (fun N : ℕ ↦
      Real.log (‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2) / (N : ℝ) +
        C_lo / (N : ℝ)) atTop (𝓝 L) := by
    simpa using ht_shift.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hhi : Tendsto (fun N : ℕ ↦
      Real.log (‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2) / (N : ℝ) +
        C_hi / (N : ℝ)) atTop (𝓝 L) := by
    simpa using ht_shift.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (max M 1)] with N hN
    have hMN : M ≤ N := le_trans (le_max_left M 1) hN
    simp only [hMN, ↓reduceDIte]
    have hs := (norm_sq_rightBoundaryVoid_sandwich hq hγ b₂ hMN).1
    have hp1 : 0 < ‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
    have hp2 : 0 < ‖cylWavefn q γ b₂‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ b₂)
    have hlog := Real.log_le_log (mul_pos hp1 hp2) hs
    rw [Real.log_mul hp1.ne' hp2.ne'] at hlog
    dsimp only [C_lo]; rw [← add_div]
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop (max M 1)] with N hN
    have hMN : M ≤ N := le_trans (le_max_left M 1) hN
    simp only [hMN, ↓reduceDIte]
    have hs := (norm_sq_rightBoundaryVoid_sandwich hq hγ b₂ hMN).2
    have hp_lhs : 0 < ‖cylWavefn q γ (rightBoundaryVoid b₂ N hMN)‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ _)
    have hp_c : 0 < (1 + r₀ / (1 - r₀) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2 :=
      mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (Real.exp_pos _).le (sq_nonneg _)))
        (lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ b₂))
    have hp0 : 0 < ‖cylWavefn q γ (0 : OrdPartition (N - M))‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq γ 0)
    have hlog := Real.log_le_log hp_lhs hs
    rw [Real.log_mul hp_c.ne' hp0.ne', add_comm] at hlog
    dsimp only [C_hi]; rw [← add_div]
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg N)

/-- Radius equality
`seriesRadius (rightBoundaryNormSeq q γ b₂) = ENNReal.ofReal (laughlinRadius)`. -/
theorem seriesRadius_rightBoundaryNormSeq_eq {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) :
    ENNReal.ofReal (laughlinRadius hq γ) = seriesRadius (rightBoundaryNormSeq q γ b₂) := by
  rw [(laughlinRadius_pos_and_eq_seriesRadius hq hγ).2]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
    have hs := summable_abs_mul_pow_of_lt_seriesRadius t.2 (by simpa using ht)
    let K := (1 + Real.exp (-cylDecayRate q γ * (q : ℝ)) /
      (1 - Real.exp (-cylDecayRate q γ * (q : ℝ))) ^ 2) * ‖cylWavefn q γ b₂‖ ^ 2
    have hK_nn : 0 ≤ K := mul_nonneg (add_nonneg zero_le_one
      (div_nonneg (Real.exp_pos _).le (sq_nonneg _))) (sq_nonneg _)
    refine (hs.mul_left K).of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) fun m ↦ ?_
    split_ifs with hm
    · rw [mul_zero]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hsand := (norm_sq_rightBoundaryVoid_sandwich hq hγ b₂
        (Nat.le_add_left M m)).2
      rw [rightBoundaryVoid, norm_sq_cylWavefn_cast] at hsand
      have heq0 : (0 : OrdPartition (m + M - M)) =
          (0 : OrdPartition m).cast (Nat.add_sub_cancel m M).symm :=
        OrdPartition.ext (funext fun _ ↦ rfl)
      have hb_eq : bConcat (0 : OrdPartition (m + M - M)) b₂ =
          (bConcat (0 : OrdPartition m) b₂).cast
            (congrArg (· + M) (Nat.add_sub_cancel m M)).symm :=
        OrdPartition.ext (funext fun k ↦ by
          rw [OrdPartition.cast_apply]
          by_cases hlt : k.1 < m
          · rw [bConcat_apply_lt _ _ (by omega), bConcat_apply_lt _ _ (by simp; omega)]; rfl
          · rw [bConcat_apply_ge _ _ (by omega), bConcat_apply_ge _ _ (by simp; omega),
              zero_ordPartition_lastVal, zero_ordPartition_lastVal, zero_add, zero_add]
            exact congrArg b₂ (Fin.ext (by simp)))
      rw [hb_eq, norm_sq_cylWavefn_cast q γ, heq0, norm_sq_cylWavefn_cast q γ] at hsand
      rw [rightBoundaryNormSeq, laughlinNormSeq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      calc ‖cylWavefn q γ (bConcat (0 : OrdPartition m) b₂)‖ ^ 2 * (t : ℝ) ^ m
          ≤ (K * ‖cylWavefn q γ (0 : OrdPartition m)‖ ^ 2) * (t : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hsand (pow_nonneg t.2 m)
        _ = K * (‖cylWavefn q γ (0 : OrdPartition m)‖ ^ 2 * (t : ℝ) ^ m) := by ring
  · refine seriesRadius_le_of_le fun m hm ↦ ?_
    rw [laughlinNormSeq, rightBoundaryNormSeq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_cylWavefn_bConcat_ge_left hq γ (0 : OrdPartition m) b₂

/-- Repaired Appendix A.3 exponential convergence theorem (`FQHS_as_MPS_Arxiv.tex`, lines
2173--2176): for `2 ≤ q`, `0 < C_q(γ)`, and any `R` with
`0 < R < (exp(C_q(γ) q) / r) / (1 + 1 / (1 - exp(-C_q(γ) q)))`, there exists `M₀ > 0` such that
`|D_m r^m - β̃(r)/μ| ≤ M₀ R^{-m}` for all `m ≥ 1` (`D_m = ‖Ψ_{(0^m, b₂), m+M}‖²`). -/
theorem rightBoundary_renewal_exp_convergence {q : ℕ} (hq : 2 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) {M : ℕ} (b₂ : OrdPartition M) {R : ℝ} (hR_pos : 0 < R)
    (hR_lt : R < Real.exp (cylDecayRate q γ * (q : ℝ)) /
        laughlinRadius (by omega : 1 ≤ q) γ /
        (1 + 1 / (1 - Real.exp (-(cylDecayRate q γ * (q : ℝ)))))) :
    let hq1 : 1 ≤ q := by omega
    let r := laughlinRadius hq1 γ
    let mu := ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) * laughlinIrredSeq q γ n * r ^ n
    ∃ M₀ > 0, ∀ m : ℕ, 1 ≤ m →
      |rightBoundaryNormSeq q γ b₂ m * r ^ m -
          renewalSumReal (rightBoundarySourceSeq q γ b₂) r / mu| ≤
        M₀ * R ^ (-(m : ℤ)) := by
  have hq1 : 1 ≤ q := by omega
  set r := laughlinRadius hq1 γ
  set c := cylDecayRate q γ * (q : ℝ)
  have hc_pos : 0 < c := mul_pos hγ (by exact_mod_cast hq1)
  have hr_pos : 0 < r := (laughlinRadius_pos_and_eq_seriesRadius hq1 hγ).1
  have hr_lt : r < 1 := laughlinRadius_lt_one hq γ
  have hr_eq := seriesRadius_rightBoundaryNormSeq_eq hq1 hγ b₂
  have hRβ := seriesRadius_rightBoundarySourceSeq_ge hq1 hγ b₂
  have hβ1 : 1 ≤ seriesRadius (rightBoundarySourceSeq q γ b₂) :=
    (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hc_pos.le)).trans hRβ
  have hden_gt1 : 1 < 1 + 1 / (1 - Real.exp (-c)) := by
    have hexp_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)
    have hpos : 0 < 1 / (1 - Real.exp (-c)) := div_pos zero_lt_one (sub_pos.mpr hexp_lt1)
    linarith
  have hR_min : ENNReal.ofReal R <
      min (seriesRadius (rightBoundarySourceSeq q γ b₂) / ENNReal.ofReal r)
        (ENNReal.ofReal (Real.exp c / r / (1 + 1 / (1 - Real.exp (-c))))) := by
    refine lt_min ?_ ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (div_pos (Real.exp_pos c) hr_pos) (by linarith))).mpr hR_lt)
    have hlt_exp : R < Real.exp c / r :=
      hR_lt.trans (div_lt_self (div_pos (Real.exp_pos c) hr_pos) hden_gt1)
    calc ENNReal.ofReal R
        < ENNReal.ofReal (Real.exp c / r) :=
          (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.exp_pos c) hr_pos)).mpr hlt_exp
      _ = ENNReal.ofReal (Real.exp c) / ENNReal.ofReal r :=
          ENNReal.ofReal_div_of_pos hr_pos
      _ ≤ seriesRadius (rightBoundarySourceSeq q γ b₂) / ENNReal.ofReal r :=
          ENNReal.div_le_div_right hRβ _
  exact renewal_exp_convergence
    (fun n _ ↦ laughlinIrredSeq_nonneg q γ n)
    (fun m _ ↦ rightBoundarySourceSeq_nonneg q γ b₂ m)
    (isDiscreteRenewalSeq_rightBoundaryNormSeq hq1 γ b₂)
    hr_pos hr_lt hr_eq hβ1 hc_pos zero_lt_one
    (fun n hn ↦ by rw [one_mul]; simpa [c, neg_mul] using laughlinIrredSeq_le hq1 hγ hn)
    hR_pos hR_min

end FeketeAndAsymptotics

/-! ### 3. Explicit Errata Counterexamples for Literal `eq:pressure` (`L2168`) -/

section ErrataCounterexamples

/-- Counterexample 1 to literal `eq:pressure` (`FQHS_as_MPS_Arxiv.tex`, line 2168):
for `q = 1` (integer quantum Hall / fermionic Laughlin state, `M = 0, b = 0`) at `γ = 4`,
`0 < cylDecayRate 1 4` holds (`4² = 16 ≥ 10 + 4`), yet `‖Ψ_{0,N}‖² = 1` for every `N ≥ 1`, so
`(ln ‖Ψ_{0,N}‖²) / N = 0` (disproving `> 1`) and `laughlinRadius = 1`. -/
theorem erratum_pressure_fermion_laughlin_counterexample :
    have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
    0 < cylDecayRate 1 4 ∧
      (∀ N : ℕ, ‖cylWavefn 1 4 (0 : OrdPartition N)‖ ^ 2 = 1) ∧
      (∀ N : ℕ, 1 ≤ N →
        Real.log (‖cylWavefn 1 4 (0 : OrdPartition N)‖ ^ 2) / (N : ℝ) = 0) ∧
      laughlinRadius (le_rfl : 1 ≤ 1) 4 = 1 := by
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have hγ : 0 < cylDecayRate 1 4 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.sqrt (2 / 3) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    have hprod : Real.pi * Real.sqrt (2 / 3) < 4 := by
      nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 / 3 : ℝ)]
    have hc : 0 < cylCoeffConst 1 / ((1 : ℕ) : ℝ) :=
      div_pos (cylCoeffConst_pos 1) (by norm_num)
    have hnum : (4 : ℝ) ^ 2 - 2 * (4 * ((1 : ℕ) : ℝ) + 1) = 6 := by norm_num
    rw [cylDecayRate_eq_add_cylCoeffConst, hnum]
    linarith
  have hnorm : ∀ N : ℕ, ‖cylWavefn 1 4 (0 : OrdPartition N)‖ ^ 2 = 1 := by
    intro N
    rw [norm_sq_cylWavefn]
    let r : { lam : SectorPart 1 N // lam.1 ⪯ rootPart 1 N 0 } :=
      ⟨⟨rootPart 1 N 0, fun _ ↦ rootPart_strictMono le_rfl 0⟩, domLE_refl _⟩
    have huniq : ∀ x : { lam : SectorPart 1 N // lam.1 ⪯ rootPart 1 N 0 }, x = r := by
      intro x
      have hsm : StrictMono x.1.1 := x.1.2 odd_one
      have hge_nat : ∀ k : ℕ, ∀ hk : k < N, k ≤ x.1.1 ⟨k, hk⟩ := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
            intro hk
            have hk0 := ih (Nat.lt_of_succ_lt hk)
            have hlt : x.1.1 ⟨k, Nat.lt_of_succ_lt hk⟩ < x.1.1 ⟨k + 1, hk⟩ :=
              hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
            omega
      have hge : ∀ i : Fin N, i.1 ≤ x.1.1 i := fun i ↦ hge_nat i.1 i.isLt
      have hwt : ∑ i : Fin N, x.1.1 i = ∑ i : Fin N, i.1 := by
        simpa [OrdPartition.weight_def, rootPart_apply] using x.2.1
      have heq_all : ∀ i : Fin N, x.1.1 i = i.1 := by
        by_contra! hne
        obtain ⟨i₀, hi₀⟩ := hne
        have hlt_sum : ∑ i : Fin N, i.1 < ∑ i : Fin N, x.1.1 i :=
          Finset.sum_lt_sum (fun i _ ↦ hge i)
            ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hge i₀) hi₀.symm⟩
        omega
      refine Subtype.ext (SectorPart.ext (OrdPartition.ext (funext fun i ↦ ?_)))
      simp [r, rootPart_apply, heq_all i]
    have huniv : (Finset.univ : Finset { lam : SectorPart 1 N // lam.1 ⪯ rootPart 1 N 0 }) =
        {r} := by ext x; simp [huniq x]
    rw [huniv, Finset.sum_singleton]
    simp [r, cylCoeff_rootPart]
  refine ⟨hγ, hnorm, fun N _ ↦ by rw [hnorm N]; simp, ?_⟩
  refine le_antisymm (laughlinRadius_le_one le_rfl 4) ?_
  have ht := tendsto_inv_laughlinNormSq_rpow le_rfl 4
  have hev : (fun N : ℕ ↦ (‖cylWavefn 1 4 (0 : OrdPartition N)‖ ^ 2)⁻¹ ^ (N : ℝ)⁻¹) =
      fun _ ↦ (1 : ℝ) := funext fun N ↦ by rw [hnorm N]; simp
  rw [hev] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds).ge

/-- Counterexample 2 to literal `eq:pressure` (`FQHS_as_MPS_Arxiv.tex`, line 2168):
whenever `1 ≤ q` and `0 < cylDecayRate q γ`, `1 / 2 ≤ laughlinRadius hq γ`, so the log-norm rate
`-ln r = lim_{N→∞} (ln ‖Ψ_{0,N}‖²) / N = sup_{N≥1} (ln ‖Ψ_{0,N}‖²) / N ≤ ln 2 < 1` is ALWAYS
strictly less than `1` (in particular for `q = 2` at `γ = 5` where `0 < cylDecayRate 2 5`).
The quantity strictly exceeding `1` for `2 ≤ q` is `r⁻¹ = exp(lim (ln C_N)/N)`. -/
theorem erratum_pressure_boson_large_gamma_counterexample :
    have : Fact ((0 : ℝ) < 5) := ⟨by norm_num⟩
    0 < cylDecayRate 2 5 ∧
      (∀ N : ℕ, 1 ≤ N →
        Real.log (‖cylWavefn 2 5 (0 : OrdPartition N)‖ ^ 2) / (N : ℝ) < 1) ∧
      -Real.log (laughlinRadius (by decide : 1 ≤ 2) 5) < 1 := by
  have : Fact ((0 : ℝ) < 5) := ⟨by norm_num⟩
  have hq1 : 1 ≤ 2 := by decide
  have hγ : 0 < cylDecayRate 2 5 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.sqrt (2 / 3) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    have hprod : Real.pi * Real.sqrt (2 / 3) < 4 := by
      nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 / 3 : ℝ)]
    have hc : 0 < cylCoeffConst 2 / ((2 : ℕ) : ℝ) :=
      div_pos (cylCoeffConst_pos 2) (by norm_num)
    have hnum : (5 : ℝ) ^ 2 - 2 * (4 * ((2 : ℕ) : ℝ) + 1) = 7 := by norm_num
    rw [cylDecayRate_eq_add_cylCoeffConst, hnum]
    linarith
  have hhalf := (laughlinRadius_ge_half_and_eq_seriesRadius hq1 hγ).1
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    exact lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have hlim_lt1 : -Real.log (laughlinRadius hq1 5) < 1 := by
    have hle : Real.log (1 / 2) ≤ Real.log (laughlinRadius hq1 5) :=
      Real.log_le_log (by norm_num) hhalf
    rw [one_div, Real.log_inv] at hle
    linarith
  refine ⟨hγ, fun N hN ↦ ?_, hlim_lt1⟩
  have hsup := (tendsto_log_laughlinNorm_div hq1 hγ).2
  have hbdd : BddAbove (Set.range fun M : { M : ℕ // 1 ≤ M } ↦
      Real.log (‖cylWavefn 2 5 (0 : OrdPartition M.1)‖ ^ 2) / (M.1 : ℝ)) := by
    refine ⟨-Real.log (laughlinRadius hq1 5), ?_⟩
    rintro _ ⟨M, rfl⟩
    have hle := laughlinRadius_le_inv_rpow hq1 5 M.2
    have hlog := Real.log_le_log (lt_of_lt_of_le (by norm_num) hhalf) hle
    have hnorm_pos : 0 < ‖cylWavefn 2 5 (0 : OrdPartition M.1)‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_sq_cylWavefn hq1 5 0)
    rw [Real.log_rpow (inv_pos.mpr hnorm_pos), Real.log_inv] at hlog
    dsimp only; rw [div_eq_inv_mul]; linarith
  have hN_le : Real.log (‖cylWavefn 2 5 (0 : OrdPartition N)‖ ^ 2) / (N : ℝ) ≤
      -Real.log (laughlinRadius hq1 5) :=
    hsup ▸ le_ciSup hbdd ⟨N, hN⟩
  exact hN_le.trans_lt hlim_lt1

end ErrataCounterexamples

end Papers.arxiv_2601_12165

end
