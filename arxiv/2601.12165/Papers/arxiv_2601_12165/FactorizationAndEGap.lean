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

public import Papers.arxiv_2601_12165.CylinderFactorization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Renewal Identity, Norm Super-Multiplicativity, and Entanglement Gap (`thm:EGap`)

Formalization of the first-renewal identity (`eq:renewal`), norm super-multiplicativity
(`eq:supermult`), `MonomerSplit` norm-square factorization, and the thin-cylinder entanglement gap
theorem (`thm:EGap`, `eq:eq:EGap2`) from Sections 1.4 (`FQHS_as_MPS_Arxiv.tex`, lines 486--515)
and 4.1--4.2 (`FQHS_as_MPS_Arxiv.tex`, lines 1560--1626) of Severin Schraven and Simone Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v1`).

## Main declarations

- `cylWavefn_eq_irred_add_sum_odot`, `norm_sq_cylWavefn_eq_irred_add_sum`: first-renewal equation
  (`eq:renewal`) and its norm-square renewal identity.
- `norm_sq_cylWavefn_bConcat_ge_mul`, `norm_sq_cylWavefn_bConcat_ge_left`,
  `norm_sq_cylWavefn_bConcat_ge_right`: norm super-multiplicativity (`eq:supermult`).
- `bConcat_three_voidSegment`, `norm_sq_cylSegWavefn_monomerSplit`,
  `norm_sq_cylWavefn_three_voidSegment_le`: three-way void-segment reassembly and norm estimates.
- `norm_sq_cylWavefn_sub_odot_le`, `norm_normalized_cylWavefn_sub_odot_le`: unnormalized
  (`eq:eq:EGap2`) and normalized (`thm:EGap`) entanglement-gap bounds.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. First-Renewal Equation (`eq:renewal`) -/

section FirstRenewal

/-- First-renewal identity `eq:renewal` (`FQHS_as_MPS_Arxiv.tex`, line 1577) for `cylWavefn`
(`1 ≤ q`, `1 ≤ N`). -/
theorem cylWavefn_eq_irred_add_sum_odot {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    cylWavefn q γ b = cylIrredWavefn q γ b +
      ∑ s ∈ (Finset.Ioo 0 N).attach,
        cylSectorCast q γ (Nat.add_sub_of_le (Finset.mem_Ioo.mp s.2).2.le)
          (cylOdot q γ (voidSegment b 0 s.1 (Finset.mem_Ioo.mp s.2).2.le)
            (cylIrredWavefn q γ (voidSegment b 0 s.1 (Finset.mem_Ioo.mp s.2).2.le))
            (cylWavefn q γ (voidSegment b s.1 N le_rfl))) := by
  classical
  rw [cylWavefn_eq_sum_segWavefn hq γ b]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun seg : Segmentation N ↦ seg = Segmentation.single N hN)]
  have hsingle : ∑ seg ∈ Finset.univ.filter
      (fun seg : Segmentation N ↦ seg = Segmentation.single N hN),
      cylSegWavefn q γ b seg = cylIrredWavefn q γ b := by
    have hf : Finset.univ.filter (fun seg : Segmentation N ↦ seg = Segmentation.single N hN) =
        {Segmentation.single N hN} := by ext s; simp
    rw [hf, Finset.sum_singleton, cylSegWavefn_single _ _ hN]
  rw [hsingle]; congr 1
  simp_rw [cylWavefn_eq_sum_segWavefn hq γ (voidSegment b _ N le_rfl)]
  have hinner : ∀ s ∈ (Finset.Ioo 0 N).attach,
      cylSectorCast q γ (Nat.add_sub_of_le (Finset.mem_Ioo.mp s.2).2.le)
        (cylOdot q γ (voidSegment b 0 s.1 (Finset.mem_Ioo.mp s.2).2.le)
          (cylIrredWavefn q γ (voidSegment b 0 s.1 (Finset.mem_Ioo.mp s.2).2.le))
          (∑ t : Segmentation (N - s.1),
            cylSegWavefn q γ (voidSegment b s.1 N le_rfl) t)) =
      ∑ t : Segmentation (N - s.1),
        cylSegWavefn q γ b
          (((Segmentation.single s.1 (Finset.mem_Ioo.mp s.2).1).append t).cast
            (Nat.add_sub_of_le (Finset.mem_Ioo.mp s.2).2.le)) := by
    intro s _
    obtain ⟨hs1, hsN⟩ := Finset.mem_Ioo.mp s.2
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let b₁ : OrdPartition s.1 := voidSegment b 0 s.1 hsN.le
    have hcast_eq : ∀ {A B : ℕ} (h : A = B) (c : OrdPartition A) (seg : Segmentation A),
        cylSectorCast q γ h (cylSegWavefn q γ c seg) =
          cylSegWavefn q γ (c.cast h) (seg.cast h) := by
      intro A B h c seg; subst h
      have hc0 : c.cast rfl = c := by ext i; rfl
      simp [hc0]
    have hb_cat : (bConcat b₁ (voidSegment b s.1 N le_rfl)).cast
        (Nat.add_sub_of_le hsN.le) = b :=
      bConcat_voidSegment b hsN.le
    rw [show cylIrredWavefn q γ b₁ = cylSegWavefn q γ b₁ (Segmentation.single s.1 hs1) from
      (cylSegWavefn_single q γ hs1 b₁).symm,
      ← cylSegWavefn_append hq γ b₁ (voidSegment b s.1 N le_rfl), hcast_eq, hb_cat]
  rw [Finset.sum_congr rfl hinner]
  refine Eq.trans ?_ (Finset.sum_sigma (Finset.Ioo 0 N).attach
    (fun x ↦ (Finset.univ : Finset (Segmentation (N - x.1))))
    (fun p ↦ cylSegWavefn q γ b
      (((Segmentation.single p.1.1 (Finset.mem_Ioo.mp p.1.2).1).append p.2).cast
        (Nat.add_sub_of_le (Finset.mem_Ioo.mp p.1.2).2.le))))
  symm
  refine Finset.sum_bij
    (fun p _ ↦
      ((Segmentation.single p.1.1 (Finset.mem_Ioo.mp p.1.2).1).append p.2).cast
        (Nat.add_sub_of_le (Finset.mem_Ioo.mp p.1.2).2.le))
    (fun p _ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      have hp := congrArg Segmentation.parts h
      simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
        List.singleton_append, List.cons.injEq] at hp
      have hsN := (Finset.mem_Ioo.mp p.1.2).2
      omega)
    (fun p₁ _ p₂ _ heq ↦ by
      have hp := congrArg Segmentation.parts heq
      simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
        List.singleton_append, List.cons.injEq] at hp
      obtain ⟨hs_eq, ht_eq⟩ := hp
      have hp1 : p₁.1 = p₂.1 := Subtype.ext hs_eq
      cases p₁ with | mk s₁ t₁ =>
      cases p₂ with | mk s₂ t₂ =>
      dsimp only at hp1 ht_eq
      subst hp1
      exact Sigma.ext rfl (heq_of_eq (Segmentation.ext ht_eq)))
    (fun seg hseg ↦ by
      have hne := (Finset.mem_filter.mp hseg).2
      rcases hp : seg.parts with _ | ⟨a, as⟩
      · have hs := seg.parts_sum; rw [hp, List.sum_nil] at hs; omega
      · rcases as with _ | ⟨a₂, as'⟩
        · exfalso; apply hne
          have hs := seg.parts_sum; rw [hp, List.sum_singleton] at hs
          exact Segmentation.ext (by simp [hp, Segmentation.parts_single, hs])
        · have ha : 1 ≤ a := seg.parts_pos a (hp ▸ List.mem_cons_self)
          have ha₂ : 1 ≤ a₂ := seg.parts_pos a₂ (hp ▸ List.mem_cons_of_mem a List.mem_cons_self)
          have hs := seg.parts_sum
          rw [hp, List.sum_cons, List.sum_cons] at hs
          have haN : a < N := by omega
          let sSub : { x // x ∈ Finset.Ioo 0 N } := ⟨a, Finset.mem_Ioo.mpr ⟨ha, haN⟩⟩
          let tSub : Segmentation (N - a) :=
            ⟨a₂ :: as', fun m hm ↦ seg.parts_pos m (hp ▸ List.mem_cons_of_mem a hm),
              by simp only [List.sum_cons]; omega⟩
          refine ⟨⟨sSub, tSub⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩,
            Segmentation.ext (by simp [sSub, tSub, Segmentation.parts_single, hp])⟩)
    fun _ _ ↦ rfl

/-- Norm-square first-renewal equation:
`‖Ψ_{b,N}‖² = ‖Ψ̂_{b,N}‖² + ∑_{s=1}^{N-1} ‖Ψ̂_{b(1,s), s}‖² ‖Ψ_{b(s+1,N), N-s}‖²`
(`1 ≤ q`, `1 ≤ N`). -/
theorem norm_sq_cylWavefn_eq_irred_add_sum {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    ‖cylWavefn q γ b‖ ^ 2 = ‖cylIrredWavefn q γ b‖ ^ 2 +
      ∑ s ∈ (Finset.Ioo 0 N).attach,
        ‖cylIrredWavefn q γ (voidSegment b 0 s.1 (Finset.mem_Ioo.mp s.2).2.le)‖ ^ 2 *
          ‖cylWavefn q γ (voidSegment b s.1 N le_rfl)‖ ^ 2 := by
  classical
  rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ b,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun seg : Segmentation N ↦ seg = Segmentation.single N hN)]
  have hsingle : ∑ seg ∈ Finset.univ.filter
      (fun seg : Segmentation N ↦ seg = Segmentation.single N hN),
      ‖cylSegWavefn q γ b seg‖ ^ 2 = ‖cylIrredWavefn q γ b‖ ^ 2 := by
    have hf : Finset.univ.filter (fun seg : Segmentation N ↦ seg = Segmentation.single N hN) =
        {Segmentation.single N hN} := by ext s; simp
    rw [hf, Finset.sum_singleton, cylSegWavefn_single _ _ hN]
  rw [hsingle]; congr 1
  simp_rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ (voidSegment b _ N le_rfl), Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_sigma (Finset.Ioo 0 N).attach
    (fun x ↦ (Finset.univ : Finset (Segmentation (N - x.1))))
    (fun p ↦ ‖cylIrredWavefn q γ (voidSegment b 0 p.1.1 (Finset.mem_Ioo.mp p.1.2).2.le)‖ ^ 2 *
      ‖cylSegWavefn q γ (voidSegment b p.1.1 N le_rfl) p.2‖ ^ 2))
  symm
  refine Finset.sum_bij
    (fun p _ ↦
      ((Segmentation.single p.1.1 (Finset.mem_Ioo.mp p.1.2).1).append p.2).cast
        (Nat.add_sub_of_le (Finset.mem_Ioo.mp p.1.2).2.le))
    (fun p _ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      have hp := congrArg Segmentation.parts h
      simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
        List.singleton_append, List.cons.injEq] at hp
      have hsN := (Finset.mem_Ioo.mp p.1.2).2; omega)
    (fun p₁ _ p₂ _ heq ↦ by
      have hp := congrArg Segmentation.parts heq
      simp only [Segmentation.parts_cast, Segmentation.parts_append, Segmentation.parts_single,
        List.singleton_append, List.cons.injEq] at hp
      obtain ⟨hs_eq, ht_eq⟩ := hp
      have hp1 : p₁.1 = p₂.1 := Subtype.ext hs_eq
      cases p₁ with | mk s₁ t₁ =>
      cases p₂ with | mk s₂ t₂ =>
      dsimp only at hp1 ht_eq; subst hp1
      exact Sigma.ext rfl (heq_of_eq (Segmentation.ext ht_eq)))
    (fun seg hseg ↦ by
      have hne := (Finset.mem_filter.mp hseg).2
      rcases hp : seg.parts with _ | ⟨a, as⟩
      · have hs := seg.parts_sum; rw [hp, List.sum_nil] at hs; omega
      · rcases as with _ | ⟨a₂, as'⟩
        · exfalso; apply hne
          have hs := seg.parts_sum; rw [hp, List.sum_singleton] at hs
          exact Segmentation.ext (by simp [hp, Segmentation.parts_single, hs])
        · have ha : 1 ≤ a := seg.parts_pos a (hp ▸ List.mem_cons_self)
          have ha₂ : 1 ≤ a₂ := seg.parts_pos a₂ (hp ▸ List.mem_cons_of_mem a List.mem_cons_self)
          have hs := seg.parts_sum
          rw [hp, List.sum_cons, List.sum_cons] at hs
          let sSub : { x // x ∈ Finset.Ioo 0 N } := ⟨a, Finset.mem_Ioo.mpr ⟨ha, by omega⟩⟩
          let tSub : Segmentation (N - a) :=
            ⟨a₂ :: as', fun m hm ↦ seg.parts_pos m (hp ▸ List.mem_cons_of_mem a hm),
              by simp only [List.sum_cons]; omega⟩
          refine ⟨⟨sSub, tSub⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩,
            Segmentation.ext (by simp [sSub, tSub, Segmentation.parts_single, hp])⟩)
    fun p _ ↦ by
      obtain ⟨hs1, hsN⟩ := Finset.mem_Ioo.mp p.1.2
      let b₁ : OrdPartition p.1.1 := voidSegment b 0 p.1.1 hsN.le
      let b₂ : OrdPartition (N - p.1.1) := voidSegment b p.1.1 N le_rfl
      rw [show ‖cylIrredWavefn q γ b₁‖ ^ 2 =
          ‖cylSegWavefn q γ b₁ (Segmentation.single p.1.1 hs1)‖ ^ 2 by
        rw [cylSegWavefn_single],
        ← norm_sq_cylSegWavefn_append hq γ b₁ b₂]
      have hb_cat : bConcat b₁ b₂ = b.cast (Nat.add_sub_of_le hsN.le).symm := by
        have hv := bConcat_voidSegment b hsN.le
        exact OrdPartition.ext (funext fun k ↦ by
          have hk := congrArg (fun x : OrdPartition N ↦
            x (Fin.cast (Nat.add_sub_of_le hsN.le) k)) hv
          simpa [b₁, b₂, OrdPartition.cast_apply] using hk)
      rw [hb_cat]
      set eqN := Nat.add_sub_of_le hsN.le
      set s12 := (Segmentation.single p.1.1 hs1).append p.2
      have hcast_norm : ∀ {A B : ℕ} (h : A = B) (c : OrdPartition B) (sg : Segmentation A),
          ‖cylSegWavefn q γ (c.cast h.symm) sg‖ ^ 2 =
            ‖cylSegWavefn q γ c (sg.cast h)‖ ^ 2 := by
        intro A B h c sg; subst h
        have hc0 : c.cast rfl = c := by ext i; rfl
        simp [hc0]
      exact hcast_norm eqN b s12

end FirstRenewal

/-! ### 2. Super-Multiplicativity (`eq:supermult`) and Entanglement Gap (`thm:EGap`) -/

section EntanglementGap

/-- Super-multiplicativity of squared cylinder wavefunction norms (`eq:supermult`,
`FQHS_as_MPS_Arxiv.tex`, line 491): `‖Ψ_{b₁, N₁}‖² ‖Ψ_{b₂, N₂}‖² ≤ ‖Ψ_{b₁+b₂, N₁+N₂}‖²`. -/
theorem norm_sq_cylWavefn_bConcat_ge_mul {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    ‖cylWavefn q γ b₁‖ ^ 2 * ‖cylWavefn q γ b₂‖ ^ 2 ≤
      ‖cylWavefn q γ (bConcat b₁ b₂)‖ ^ 2 := by
  classical
  rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ b₁, norm_sq_cylWavefn_eq_sum_segWavefn hq γ b₂,
    norm_sq_cylWavefn_eq_sum_segWavefn hq γ (bConcat b₁ b₂), Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_product', ← norm_sq_cylSegWavefn_append hq γ b₁ b₂]
  let f : Segmentation N₁ × Segmentation N₂ → Segmentation (N₁ + N₂) :=
    fun p ↦ p.1.append p.2
  calc ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Segmentation N₁ × Segmentation N₂)),
          ‖cylSegWavefn q γ (bConcat b₁ b₂) (f p)‖ ^ 2
      = ∑ seg ∈ (Finset.univ ×ˢ Finset.univ).image f,
          ‖cylSegWavefn q γ (bConcat b₁ b₂) seg‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Segmentation.append_injective h)]
    _ ≤ ∑ seg : Segmentation (N₁ + N₂), ‖cylSegWavefn q γ (bConcat b₁ b₂) seg‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Second inequality of `eq:supermult` (`FQHS_as_MPS_Arxiv.tex`, line 491):
`‖Ψ_{b₁, N₁}‖² ≤ ‖Ψ_{b₁+b₂, N₁+N₂}‖²`. -/
theorem norm_sq_cylWavefn_bConcat_ge_left {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    ‖cylWavefn q γ b₁‖ ^ 2 ≤ ‖cylWavefn q γ (bConcat b₁ b₂)‖ ^ 2 :=
  (le_mul_of_one_le_right (sq_nonneg _) (one_le_norm_sq_cylWavefn hq γ b₂)).trans
    (norm_sq_cylWavefn_bConcat_ge_mul hq γ b₁ b₂)

/-- Right-factor monotonicity `‖Ψ_{b₂, N₂}‖² ≤ ‖Ψ_{b₁+b₂, N₁+N₂}‖²` (`1 ≤ q`). -/
theorem norm_sq_cylWavefn_bConcat_ge_right {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    ‖cylWavefn q γ b₂‖ ^ 2 ≤ ‖cylWavefn q γ (bConcat b₁ b₂)‖ ^ 2 :=
  (le_mul_of_one_le_left (sq_nonneg _) (one_le_norm_sq_cylWavefn hq γ b₁)).trans
    (norm_sq_cylWavefn_bConcat_ge_mul hq γ b₁ b₂)

/-- Norm-square invariance of `cylWavefn` under `OrdPartition.cast`. -/
theorem norm_sq_cylWavefn_cast (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N)
    (b : OrdPartition M) : ‖cylWavefn q γ (b.cast h)‖ ^ 2 = ‖cylWavefn q γ b‖ ^ 2 := by
  subst h; have hb : b.cast rfl = b := by ext i; rfl
  rw [hb]

/-- Norm-square invariance of `cylIrredWavefn` under `OrdPartition.cast`. -/
theorem norm_sq_cylIrredWavefn_cast (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N)
    (b : OrdPartition M) : ‖cylIrredWavefn q γ (b.cast h)‖ ^ 2 = ‖cylIrredWavefn q γ b‖ ^ 2 := by
  subst h; have hb : b.cast rfl = b := by ext i; rfl
  rw [hb]

/-- Three-way void-segment reassembly: concatenating `voidSegment b 0 M₁`,
`voidSegment b M₁ (M₁ + M₂)`, and `voidSegment b (M₁ + M₂) N` recovers `b`. -/
theorem bConcat_three_voidSegment {N M₁ M₂ M₃ : ℕ} (hsum : M₁ + M₂ + M₃ = N)
    (b : OrdPartition N) :
    let c₁ : OrdPartition M₁ :=
      (voidSegment b 0 M₁ (by omega)).cast (Nat.sub_zero M₁)
    let c₂ : OrdPartition M₂ :=
      (voidSegment b M₁ (M₁ + M₂) (by omega)).cast (Nat.add_sub_cancel_left M₁ M₂)
    let c₃ : OrdPartition M₃ :=
      (voidSegment b (M₁ + M₂) N le_rfl).cast (by omega)
    (bConcat (bConcat c₁ c₂) c₃).cast hsum = b := by
  intro c₁ c₂ c₃
  have hv12 := bConcat_voidSegment (voidSegment b 0 (M₁ + M₂) (by omega)) (Nat.le_add_right M₁ M₂)
  have hv := bConcat_voidSegment b (show M₁ + M₂ ≤ N by omega)
  have hc12 : bConcat c₁ c₂ =
      (voidSegment b 0 (M₁ + M₂) (by omega)).cast (Nat.sub_zero (M₁ + M₂)) := by
    ext k
    have hk := congrArg (fun p : OrdPartition (M₁ + M₂ - 0) ↦
      p ⟨k.1, by omega⟩) hv12
    simp only [OrdPartition.cast_apply] at hk ⊢
    by_cases hlt : k.1 < M₁
    · rw [bConcat_apply_lt _ _ hlt]
      rw [bConcat_apply_lt _ _ (by simpa using hlt)] at hk
      simp [c₁, voidSegment_apply] at hk ⊢
    · have hge := not_lt.mp hlt
      rw [bConcat_apply_ge _ _ hge]
      rw [bConcat_apply_ge _ _ (by simpa using hge)] at hk
      have hl : c₁.lastVal =
          (voidSegment (voidSegment b 0 (M₁ + M₂) (by omega)) 0 M₁ (by omega)).lastVal := by
        rcases Nat.eq_zero_or_pos M₁ with rfl | hpos
        · simp
        · rw [c₁.lastVal_of_pos hpos, OrdPartition.lastVal_of_pos _ (by omega)]
          simp [c₁, voidSegment_apply]
      rw [hl]
      have hc2_eq : c₂ ⟨k.1 - M₁, by omega⟩ =
          voidSegment (voidSegment b 0 (M₁ + M₂) (by omega)) M₁ (M₁ + M₂ - 0) le_rfl
            ⟨k.1 - M₁, by omega⟩ := by
        simp only [c₂, OrdPartition.cast_apply, voidSegment_apply]
        rcases Nat.eq_zero_or_pos M₁ with rfl | hpos
        · simp
        · have hcond1 : 0 < M₁ ∧ M₁ ≤ N := ⟨hpos, by omega⟩
          have hcond2 : 0 < M₁ ∧ M₁ ≤ M₁ + M₂ - 0 := ⟨hpos, by omega⟩
          simp only [hcond1, hcond2, and_self, ↓reduceDIte]; simp
      rw [hc2_eq]
      simpa [show (⟨k.1 - M₁, by omega⟩ : Fin (M₁ + M₂ - 0 - M₁)).1 = k.1 - M₁ from rfl] using hk
  ext k
  have hk := congrArg (fun p : OrdPartition N ↦ p k) hv
  simp only [OrdPartition.cast_apply] at hk ⊢
  by_cases hlt : k.1 < M₁ + M₂
  · rw [bConcat_apply_lt _ _ (by simpa using hlt), hc12]
    rw [bConcat_apply_lt _ _ (by simpa using hlt)] at hk
    simp at hk ⊢
  · have hge := not_lt.mp hlt
    rw [bConcat_apply_ge _ _ (by simpa using hge), hc12]
    rw [bConcat_apply_ge _ _ (by simpa using hge)] at hk
    have hl : ((voidSegment b 0 (M₁ + M₂) (by omega)).cast
        (Nat.sub_zero (M₁ + M₂))).lastVal =
        (voidSegment b 0 (M₁ + M₂) (by omega)).lastVal := by
      rcases Nat.eq_zero_or_pos (M₁ + M₂) with h0 | hpos
      · obtain ⟨rfl, rfl⟩ : M₁ = 0 ∧ M₂ = 0 := ⟨by omega, by omega⟩; simp
      · rw [OrdPartition.lastVal_of_pos _ hpos, OrdPartition.lastVal_of_pos _ (by omega)]; rfl
    rw [hl]
    simpa [c₃] using hk

/-- Norm-square factorization of `cylSegWavefn` along a `MonomerSplit N idx` (`1 ≤ q`). -/
theorem norm_sq_cylSegWavefn_monomerSplit {q N idx : ℕ} (hq : 1 ≤ q) (_hidx : idx < N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (sp : MonomerSplit N idx) :
    let c₁ : OrdPartition sp.M₁ :=
      (voidSegment b 0 sp.M₁ (by have := sp.sum_eq; omega)).cast (Nat.sub_zero sp.M₁)
    let c₂ : OrdPartition sp.M₂ :=
      (voidSegment b sp.M₁ (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega)).cast
        (Nat.add_sub_cancel_left sp.M₁ sp.M₂)
    let c₃ : OrdPartition sp.M₃ :=
      (voidSegment b (sp.M₁ + sp.M₂) N le_rfl).cast (by have := sp.sum_eq; omega)
    ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
      ‖cylSegWavefn q γ c₁ sp.leftSeg‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 *
        ‖cylSegWavefn q γ c₃ sp.rightSeg‖ ^ 2 := by
  intro c₁ c₂ c₃
  have hb := bConcat_three_voidSegment sp.sum_eq b
  change (bConcat (bConcat c₁ c₂) c₃).cast sp.sum_eq = b at hb
  rw [MonomerSplit.toSeg_def]
  set seg123 := (sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos)).append sp.rightSeg
  have hcast : ∀ {A B : ℕ} (h : A = B) (d : OrdPartition A) (sg : Segmentation A),
      ‖cylSegWavefn q γ (d.cast h) (sg.cast h)‖ ^ 2 = ‖cylSegWavefn q γ d sg‖ ^ 2 := by
    intro A B h d sg; subst h
    have hd0 : d.cast rfl = d := by ext i; rfl
    simp [hd0]
  rw [← hb, hcast sp.sum_eq (bConcat (bConcat c₁ c₂) c₃) seg123,
    norm_sq_cylSegWavefn_append hq γ (bConcat c₁ c₂) c₃,
    norm_sq_cylSegWavefn_append hq γ c₁ c₂, cylSegWavefn_single]

/-- Product of outer void-segment norms is bounded by `‖Ψ_{b,N}‖²` (`1 ≤ q`). -/
theorem norm_sq_cylWavefn_three_voidSegment_le {q N M₁ M₂ M₃ : ℕ} (hq : 1 ≤ q)
    (hsum : M₁ + M₂ + M₃ = N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    let c₁ : OrdPartition M₁ :=
      (voidSegment b 0 M₁ (by omega)).cast (Nat.sub_zero M₁)
    let c₃ : OrdPartition M₃ :=
      (voidSegment b (M₁ + M₂) N le_rfl).cast (by omega)
    ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2 ≤ ‖cylWavefn q γ b‖ ^ 2 := by
  intro c₁ c₃
  let c₂ : OrdPartition M₂ :=
    (voidSegment b M₁ (M₁ + M₂) (by omega)).cast (Nat.add_sub_cancel_left M₁ M₂)
  have hb := bConcat_three_voidSegment hsum b
  change (bConcat (bConcat c₁ c₂) c₃).cast hsum = b at hb
  calc ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2
      ≤ ‖cylWavefn q γ (bConcat c₁ c₂)‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_sq_cylWavefn_bConcat_ge_left hq γ c₁ c₂) (sq_nonneg _)
    _ ≤ ‖cylWavefn q γ (bConcat (bConcat c₁ c₂) c₃)‖ ^ 2 :=
        norm_sq_cylWavefn_bConcat_ge_mul hq γ (bConcat c₁ c₂) c₃
    _ = ‖cylWavefn q γ ((bConcat (bConcat c₁ c₂) c₃).cast hsum)‖ ^ 2 :=
        (norm_sq_cylWavefn_cast q γ hsum _).symm
    _ = ‖cylWavefn q γ b‖ ^ 2 := by rw [hb]

private lemma sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have hid : ∀ n : ℕ, (1 - r) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k =
      r - r ^ (n + 1) * (1 + (n : ℝ) * (1 - r)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast; ring
  have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  rw [le_div_iff₀' h1r, hid K]
  have hnonneg : 0 ≤ r ^ (K + 1) * (1 + (K : ℝ) * (1 - r)) :=
    mul_nonneg (pow_nonneg hr0 _) (add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hr1.le)))
  linarith

/-- Unnormalized entanglement-gap estimate `eq:eq:EGap2` (`FQHS_as_MPS_Arxiv.tex`, line 1602):
for `1 ≤ q` and `0 < C_q(γ)`,
`‖Ψ_{b, N} - Ψ_{b₁, N₁} ⊙ Ψ_{b₂, N₂}‖² ≤ (e^{-C_q(γ) q} / (1 - e^{-C_q(γ) q})²) ‖Ψ_{b, N}‖²`. -/
theorem norm_sq_cylWavefn_sub_odot_le {q N₁ N₂ : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    ‖cylWavefn q γ (bConcat b₁ b₂) -
        cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂)‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ * (q : ℝ)) /
        (1 - Real.exp (-cylDecayRate q γ * (q : ℝ))) ^ 2 *
        ‖cylWavefn q γ (bConcat b₁ b₂)‖ ^ 2 := by
  classical
  let r : ℝ := Real.exp (-cylDecayRate q γ * (q : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    nlinarith)
  have hc : ∀ {A B : ℕ} (h : A = B) (c : OrdPartition A),
      cylWavefn q γ (c.cast h) = cylSectorCast q γ h (cylWavefn q γ c) := by
    intro A B h c; subst h
    have hc0 : c.cast rfl = c := by ext i; rfl
    simp [hc0]
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · have hzero : cylWavefn q γ (bConcat b₁ b₂) -
        cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂) = 0 := by
      rw [cylOdot_zero_left hq γ b₁, sub_eq_zero]
      have hb : bConcat b₁ b₂ = b₂.cast (Nat.zero_add N₂).symm :=
        OrdPartition.ext (funext fun k ↦ by
          rw [bConcat_apply_ge _ _ (Nat.zero_le k.1), OrdPartition.cast_apply, b₁.lastVal_zero,
            zero_add]
          exact congrArg b₂ (Fin.ext (by simp)))
      rw [hb]; exact hc (Nat.zero_add N₂).symm b₂
    rw [hzero, norm_zero, sq, zero_mul]; positivity
  · rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
    · have hzero : cylWavefn q γ (bConcat b₁ b₂) -
          cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂) = 0 := by
        rw [cylOdot_zero_right hq γ b₁ b₂, sub_eq_zero]
        have hb : bConcat b₁ b₂ = b₁.cast (Nat.add_zero N₁).symm :=
          OrdPartition.ext (funext fun k ↦ by
            rw [bConcat_apply_lt _ _ k.isLt, OrdPartition.cast_apply]
            exact congrArg b₁ (Fin.ext (by simp)))
        rw [hb]; exact hc (Nat.add_zero N₁).symm b₁
      rw [hzero, norm_zero, sq, zero_mul]; positivity
    · let b := bConcat b₁ b₂
      let N := N₁ + N₂
      have hidx : N₁ < N := by omega
      have hodot_eq : cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂) =
          ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ seg.hasBoundaryAt N₁),
            cylSegWavefn q γ b seg := by
        rw [cylWavefn_eq_sum_segWavefn hq γ b₁, cylWavefn_eq_sum_segWavefn hq γ b₂,
          clm_sum_apply₂]
        simp_rw [← cylSegWavefn_append hq γ b₁ b₂]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ ↦ p.1.append p.2)
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by omega, p.1, p.2.cast (Nat.add_sub_cancel_left N₁ N₂).symm, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Segmentation.append_injective h)
          (fun seg hseg ↦ by
            obtain ⟨_, s₁, s₂, hp⟩ := (Finset.mem_filter.mp hseg).2
            exact ⟨(s₁, s₂.cast (Nat.add_sub_cancel_left N₁ N₂)),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Segmentation.ext hp.symm⟩)
          fun _ _ ↦ rfl
      have hsub_eq : cylWavefn q γ (bConcat b₁ b₂) -
            cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂) =
          ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ seg.hasBoundaryAt N₁),
            cylSegWavefn q γ b seg := by
        change cylWavefn q γ b - cylOdot q γ b₁ (cylWavefn q γ b₁) (cylWavefn q γ b₂) = _
        rw [hodot_eq, cylWavefn_eq_sum_segWavefn hq γ b,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun seg : Segmentation N ↦ seg.hasBoundaryAt N₁),
          add_sub_cancel_left]
      rw [hsub_eq, norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
      let _ : Fintype (MonomerSplit N N₁) :=
        Fintype.ofEquiv (Segmentation N) (monomerSplitEquiv hidx).symm
      have hbij : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ seg.hasBoundaryAt N₁),
            ‖cylSegWavefn q γ b seg‖ ^ 2 =
          ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit N N₁ ↦ sp.M₁ < N₁),
            ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun sp _ ↦ sp.toSeg)
          (fun sp hsp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [sp.hasBoundaryAt_toSeg_iff hidx]
            exact (Finset.mem_filter.mp hsp).2.ne⟩)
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
      let dom := (Finset.range (N + 1)).sigma fun k ↦ Finset.Ico (N₁ - k) N₁
      let fiber (p : Σ _ : ℕ, ℕ) : Finset (MonomerSplit N N₁) :=
        Finset.univ.filter fun sp ↦ sp.M₂ - 1 = p.1 ∧ sp.M₁ = p.2
      have hpart : ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit N N₁ ↦ sp.M₁ < N₁),
            ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
          ∑ p ∈ dom, ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext sp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Sigma.exists, dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, fiber]
          constructor
          · intro hlt
            have hsum := sp.sum_eq; have hhi := sp.idx_lt; have hm2 := sp.M₂_pos
            exact ⟨sp.M₂ - 1, sp.M₁, ⟨by omega, by omega, hlt⟩, rfl, rfl⟩
          · rintro ⟨k, m₁, ⟨_, _, hm₁⟩, _, rfl⟩; exact hm₁
        · intro p₁ _ p₂ _ hne s hs₁ hs₂ x hx
          obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp (hs₁ hx)
          obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp (hs₂ hx)
          exact False.elim (hne (Sigma.ext (h1a.symm.trans h2a) (heq_of_eq (h1b.symm.trans h2b))))
      have hslice : ∀ p ∈ dom,
          ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 ≤
            r ^ p.1 * ‖cylWavefn q γ b‖ ^ 2 := by
        intro p hp
        by_cases hne_f : (fiber p).Nonempty
        · obtain ⟨sp₀, hsp₀⟩ := hne_f
          obtain ⟨_, hk₀, hm₁₀⟩ := Finset.mem_filter.mp hsp₀
          set k := p.1; set m₁ := p.2
          set m₂ := k + 1
          have hm₂_0 : sp₀.M₂ = m₂ := by have := sp₀.M₂_pos; omega
          have hm₁_lt : m₁ < N₁ := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).2).2
          have hN1_lt : N₁ < m₁ + m₂ := by have := sp₀.idx_lt; omega
          have hsum_le : m₁ + m₂ ≤ N := by have := sp₀.sum_eq; omega
          set m₃ := N - (m₁ + m₂)
          have hmsum : m₁ + m₂ + m₃ = N := by omega
          let c₁ : OrdPartition m₁ :=
            (voidSegment b 0 m₁ (by omega)).cast (Nat.sub_zero m₁)
          let c₂ : OrdPartition m₂ :=
            (voidSegment b m₁ (m₁ + m₂) (by omega)).cast (Nat.add_sub_cancel_left m₁ m₂)
          let c₃ : OrdPartition m₃ :=
            (voidSegment b (m₁ + m₂) N le_rfl).cast (by omega)
          have hslice_eq : ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
              ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 *
                ‖cylWavefn q γ c₃‖ ^ 2 := by
            rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₁,
              norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₃, Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            symm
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
                cases sp
                dsimp only at hm₁_eq hm₂_eq hm₃_eq
                subst hm₁_eq; subst hm₂_eq; subst hm₃_eq
                exact ⟨⟨_, _⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
              fun lr _ ↦ by
                have hm := norm_sq_cylSegWavefn_monomerSplit hq hidx γ b
                  { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                    le_idx := hm₁_lt.le, idx_lt := hN1_lt, leftSeg := lr.1, rightSeg := lr.2 }
                dsimp only at hm; exact hm.symm
          rw [hslice_eq]
          have hirr := norm_sq_cylIrredWavefn_le_q_pred hq (by omega : 1 ≤ m₂) hγ c₂
          have hexp_eq : Real.exp (-cylDecayRate q γ * ((q * (m₂ - 1) : ℕ) : ℝ)) = r ^ k := by
            simp only [m₂, Nat.add_sub_cancel, r, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
          rw [hexp_eq] at hirr
          have hout := norm_sq_cylWavefn_three_voidSegment_le hq hmsum γ b
          dsimp only at hout
          calc ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2
              = ‖cylIrredWavefn q γ c₂‖ ^ 2 *
                  (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2) := by ring
            _ ≤ r ^ k * ‖cylWavefn q γ b‖ ^ 2 :=
                mul_le_mul hirr hout (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                  (pow_nonneg hr_pos.le k)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
          exact mul_nonneg (pow_nonneg hr_pos.le _) (sq_nonneg _)
      calc ∑ sp ∈ Finset.univ.filter (fun sp : MonomerSplit N N₁ ↦ sp.M₁ < N₁),
              ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2
          ≤ ∑ p ∈ dom, r ^ p.1 * ‖cylWavefn q γ b‖ ^ 2 := hpart ▸ Finset.sum_le_sum hslice
        _ = ∑ k ∈ Finset.range (N + 1),
              ∑ _m₁ ∈ Finset.Ico (N₁ - k) N₁, r ^ k * ‖cylWavefn q γ b‖ ^ 2 := by
            rw [Finset.sum_sigma]
        _ ≤ ∑ k ∈ Finset.range (N + 1), (k : ℝ) * r ^ k * ‖cylWavefn q γ b‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            have hcard : ((Finset.Ico (N₁ - k) N₁).card : ℝ) ≤ (k : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast (show N₁ - (N₁ - k) ≤ k by omega)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard (pow_nonneg hr_pos.le k)) (sq_nonneg _)
        _ = (∑ k ∈ Finset.range (N + 1), (k : ℝ) * r ^ k) * ‖cylWavefn q γ b‖ ^ 2 := by
            rw [Finset.sum_mul]
        _ ≤ r / (1 - r) ^ 2 * ‖cylWavefn q γ b‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (sum_nat_mul_pow_le hr_pos.le hr_lt N) (sq_nonneg _)

/-- General normed-space bound `‖u / ‖u‖ - w / ‖w‖‖ ≤ 2 ‖u - w‖ / ‖u‖` for nonzero vectors. -/
private lemma norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u w : E} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖) :
    ‖(‖u‖ : ℂ)⁻¹ • u - (‖w‖ : ℂ)⁻¹ • w‖ ≤ 2 * ‖u - w‖ / ‖u‖ := by
  have heq : (‖u‖ : ℂ)⁻¹ • u - (‖w‖ : ℂ)⁻¹ • w =
      (‖u‖ : ℂ)⁻¹ • (u - w) + ((‖u‖ : ℂ)⁻¹ - (‖w‖ : ℂ)⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖(‖u‖ : ℂ)⁻¹ • (u - w)‖ = ‖u - w‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le, div_eq_inv_mul]
  have h2 : ‖((‖u‖ : ℂ)⁻¹ - (‖w‖ : ℂ)⁻¹) • w‖ ≤ ‖u - w‖ / ‖u‖ := by
    have hdiff : (‖u‖ : ℂ)⁻¹ - (‖w‖ : ℂ)⁻¹ = (((‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) : ℝ) : ℂ) := by
      have hu0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      push_cast; field_simp [hu0, hw0]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hu hw), div_mul_eq_mul_div, mul_div_mul_right _ _ hw.ne',
      abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u w) hu.le
  calc ‖(‖u‖ : ℂ)⁻¹ • u - (‖w‖ : ℂ)⁻¹ • w‖
      ≤ ‖(‖u‖ : ℂ)⁻¹ • (u - w)‖ + ‖((‖u‖ : ℂ)⁻¹ - (‖w‖ : ℂ)⁻¹) • w‖ :=
        heq ▸ norm_add_le _ _
    _ ≤ ‖u - w‖ / ‖u‖ + ‖u - w‖ / ‖u‖ := add_le_add h1.le h2
    _ = 2 * ‖u - w‖ / ‖u‖ := by ring

/-- Theorem 1.5 (`thm:EGap`, `FQHS_as_MPS_Arxiv.tex`, line 511): normalized thin-cylinder
entanglement-gap bound:
`‖Ψ_{b,N}/‖Ψ_{b,N}‖ - (Ψ_{b₁,N₁}/‖Ψ_{b₁,N₁}‖) ⊙ (Ψ_{b₂,N₂}/‖Ψ_{b₂,N₂}‖)‖ ≤
  2 e^{-C_q(γ) q / 2} / (1 - e^{-C_q(γ) q})`. -/
theorem norm_normalized_cylWavefn_sub_odot_le {q N₁ N₂ : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    let b := bConcat b₁ b₂
    ‖(‖cylWavefn q γ b‖ : ℂ)⁻¹ • cylWavefn q γ b -
        cylOdot q γ b₁ ((‖cylWavefn q γ b₁‖ : ℂ)⁻¹ • cylWavefn q γ b₁)
          ((‖cylWavefn q γ b₂‖ : ℂ)⁻¹ • cylWavefn q γ b₂)‖ ≤
      2 * Real.exp (-cylDecayRate q γ * (q : ℝ) / 2) /
        (1 - Real.exp (-cylDecayRate q γ * (q : ℝ))) := by
  intro b
  set u := cylWavefn q γ b
  set u₁ := cylWavefn q γ b₁
  set u₂ := cylWavefn q γ b₂
  set w := cylOdot q γ b₁ u₁ u₂
  have hu_pos : 0 < ‖u‖ := by
    have h1 := one_le_norm_sq_cylWavefn hq γ b
    nlinarith [norm_nonneg u]
  have hu₁_pos : 0 < ‖u₁‖ := by
    have h1 := one_le_norm_sq_cylWavefn hq γ b₁
    nlinarith [norm_nonneg u₁]
  have hu₂_pos : 0 < ‖u₂‖ := by
    have h1 := one_le_norm_sq_cylWavefn hq γ b₂
    nlinarith [norm_nonneg u₂]
  have hw_norm_sq : ‖w‖ ^ 2 = (‖u₁‖ * ‖u₂‖) ^ 2 := by
    rw [mul_pow]
    exact norm_sq_cylOdot_eq_mul γ b₁ u₁ u₂ (cylWavefn_orbital_lt hq γ b₁)
  have hw_norm : ‖w‖ = ‖u₁‖ * ‖u₂‖ := by
    nlinarith [norm_nonneg w, mul_pos hu₁_pos hu₂_pos]
  have hw_pos : 0 < ‖w‖ := hw_norm ▸ mul_pos hu₁_pos hu₂_pos
  have hodot_smul : cylOdot q γ b₁ ((‖u₁‖ : ℂ)⁻¹ • u₁) ((‖u₂‖ : ℂ)⁻¹ • u₂) =
      (‖w‖ : ℂ)⁻¹ • w := by
    rw [map_smul, (cylOdot q γ b₁).map_smul, smul_apply, smul_smul,
      hw_norm, Complex.ofReal_mul, mul_inv, mul_comm]
  rw [hodot_smul]
  have h1r : 0 < 1 - Real.exp (-cylDecayRate q γ * (q : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
      nlinarith))
  let K : ℝ := Real.exp (-cylDecayRate q γ * (q : ℝ) / 2) /
    (1 - Real.exp (-cylDecayRate q γ * (q : ℝ)))
  have hK_pos : 0 < K := div_pos (Real.exp_pos _) h1r
  have hsq : ‖u - w‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
    refine (norm_sq_cylWavefn_sub_odot_le hq hγ b₁ b₂).trans_eq ?_
    dsimp only [K]
    rw [mul_pow, div_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have hdiff : ‖u - w‖ ≤ K * ‖u‖ := by
    nlinarith [norm_nonneg (u - w), mul_pos hK_pos hu_pos]
  calc ‖(‖u‖ : ℂ)⁻¹ • u - (‖w‖ : ℂ)⁻¹ • w‖
      ≤ 2 * ‖u - w‖ / ‖u‖ := norm_inv_norm_smul_sub_le hu_pos hw_pos
    _ ≤ 2 * (K * ‖u‖) / ‖u‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_two) hu_pos.le
    _ = 2 * K := by field_simp [hu_pos.ne']
    _ = 2 * Real.exp (-cylDecayRate q γ * (q : ℝ) / 2) /
          (1 - Real.exp (-cylDecayRate q γ * (q : ℝ))) := (mul_div_assoc _ _ _).symm

end EntanglementGap

end Papers.arxiv_2601_12165

end
