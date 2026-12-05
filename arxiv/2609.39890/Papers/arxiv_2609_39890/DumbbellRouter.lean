module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.DumbbellSwitch
import Mathlib.Data.ZMod.Basic

/-!
# Dumbbell Bridge Scattering, All-Time Non-PST, Bias Fidelity, and Switch Router

Arrival-time (`t = m + 1 + n`) scattering fidelity `64 / 81` and unconditional all-time
non-existence of Perfect State Transfer on the all-positive dumbbell `Σ₁ = dumbbellAllPos m n`,
general bias-`α` arrival-time state-transfer fidelity `16 α² (1 - α)²` on the negative-bridge
dumbbell `Σ₂ = dumbbellNegBridge m n` (with specialization to `D_{4, 0, 6}`), Theorem 1
contrasting `Σ₂` and `Σ₁`, and the reconfigurable sign-controlled topological `QuantumRouter`
switch (`arXiv:2609.39890v1`, Section 5).

## Main declarations

- `Papers.arxiv_2609_39890.dumbbellAllPos_szegedyWalk_symm_eq`,
  `Papers.arxiv_2609_39890.dumbbellAllPos_arrival_inner`,
  `Papers.arxiv_2609_39890.dumbbellAllPos_stateFidelity_arrival`,
  `Papers.arxiv_2609_39890.dumbbellAllPos_szegedyWalk_pow_source_ne`,
  `Papers.arxiv_2609_39890.dumbbellAllPos_not_hasPST_arrival`: back-scattering amplitude
  `-1 / 3`, arrival-time overlap `8 / 9`, fidelity `64 / 81`, and non-PST at `t = m + 1 + n` on
  `Σ₁`.
- `Papers.arxiv_2609_39890.dumbbellAllPos_not_hasPST`,
  `Papers.arxiv_2609_39890.dumbbellAllPos_not_admitsPST`: unconditional all-time
  non-existence of Perfect State Transfer between `0` and `2m + n` on `Σ₁` at `α = 1 / 2`.
- `Papers.arxiv_2609_39890.dumbbellNegBridge_arrival_inner`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_stateFidelity_arrival`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_hasPST_arrival_iff`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_stateFidelity_gt_two_thirds`,
  `Papers.arxiv_2609_39890.dumbbellD406_stateFidelity_arrival`,
  `Papers.arxiv_2609_39890.dumbbellD406_hasPST_six_iff`,
  `Papers.arxiv_2609_39890.dumbbellD406_stateFidelity_gt_two_thirds`,
  `Papers.arxiv_2609_39890.dumbbellD406_stateFidelity_quarter_six`: general `α ∈ [0, 1]`
  arrival-time fidelity `16 α² (1 - α)²`, unique PST bias `α = 1 / 2`, `> 2 / 3` window on
  `Σ₂` and `D_{4, 0, 6}`, and `α = 1 / 4` single-pass witness `9 / 16 < 2 / 3`.
- `Papers.arxiv_2609_39890.dumbbell_effect_of_sign`: Theorem 1 combining arrival-time PST on
  `Σ₂` with global non-PST on `Σ₁`.
- `Papers.arxiv_2609_39890.dumbbellSwitchRouter`,
  `Papers.arxiv_2609_39890.dumbbellTransmissionRouter`,
  `Papers.arxiv_2609_39890.dumbbellSwitchRouter_forwardsWithPhase_neg`,
  `Papers.arxiv_2609_39890.dumbbellSwitchRouter_isDeterministic`,
  `Papers.arxiv_2609_39890.dumbbellTransmissionRouter_isDeterministic`,
  `Papers.arxiv_2609_39890.dumbbellSwitchRouter_not_forwardsTo_pos`,
  `Papers.arxiv_2609_39890.dumbbellSwitchRouter_transferFidelity_pos_arrival`: sign-controlled
  topological quantum switch router in transmission (`.neg`) and optical-delay (`.pos`) modes.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 5:
- `Glued_Tree.tex:915–928` (Figure 4(b)–(c), `D_{4, 0, 6}` fidelity vs. `α` and `t`):
  `dumbbellNegBridge_stateFidelity_arrival`, `dumbbellNegBridge_hasPST_arrival_iff`,
  `dumbbellNegBridge_stateFidelity_gt_two_thirds`, `dumbbellD406_stateFidelity_arrival`,
  `dumbbellD406_hasPST_six_iff`, `dumbbellD406_stateFidelity_gt_two_thirds`,
  `dumbbellD406_stateFidelity_quarter_six`.
- `Glued_Tree.tex:1007–1088` (Theorem 1):
  `dumbbellAllPos_stateFidelity_arrival`, `dumbbellAllPos_szegedyWalk_pow_source_ne`,
  `dumbbellAllPos_not_hasPST_arrival`, `dumbbellAllPos_not_admitsPST`, `dumbbell_effect_of_sign`.
- `Glued_Tree.tex:1090–1105` (Topological switch quantum router, optical delay and transmission
  modes): `dumbbellSwitchRouter`, `dumbbellTransmissionRouter`,
  `dumbbellSwitchRouter_forwardsWithPhase_neg`, `dumbbellSwitchRouter_isDeterministic`,
  `dumbbellTransmissionRouter_isDeterministic`, `dumbbellSwitchRouter_not_forwardsTo_pos`,
  `dumbbellSwitchRouter_transferFidelity_pos_arrival`.

## Formalization Notes

Figure 4(b) (`Glued_Tree.tex:919`, `max_fidelity_vs_alpha_G3_0_to_7.pdf`) plots the multi-step
maximum fidelity `max_{1 ≤ t ≤ 1000} |⟨7 | (U_α)^t | 0⟩|²` sampled on `51` points (`0.00, 0.02,
..., 1.00`, step `0.02`); its caption states *"PST occurs only for `α = 0.5`. The fidelity is more
than `2/3` for `0.25 ≤ α ≤ 0.74`"*. While all-time PST uniqueness `AdmitsPST α 0 7 ↔ α = 1 / 2`
holds (`Papers.arxiv_2609_39890.dumbbellD406_admitsPST_iff` in `DumbbellD406.lean`), the `2 / 3`
threshold claim fails both at single-pass `t = 6` (`16 α² (1 - α)²` exceeds `2 / 3` on `[3 / 10,
7 / 10]` by `dumbbellD406_stateFidelity_gt_two_thirds` and equals `9 / 16 < 2 / 3` at `α = 1 / 4` by
`dumbbellD406_stateFidelity_quarter_six`) and over `1 ≤ t ≤ 1000` between sample points (proved at
`α = 9 / 34 ∈ [1 / 4, 74 / 100]` in `dumbbellD406_stateFidelity_nine_thirty_fourths_lt` in
`DumbbellD406.lean`). See `README.md#formalization-notes` Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Shared Bridge-Crossing Overlap Reduction -/

section BridgeOverlap

variable {m n : ℕ}

private theorem dumbbellDart_eq_mk (c : Graph.Sign) (u v : Fin (2 * m + 2 * n))
    (h : (dumbbellEvenGraph m n).Adj u v) :
    dumbbellDart c u v h = ⟨(u, v), (dumbbellSigned_adj_iff m n c u v).mpr h⟩ := rfl

private def leftInDart₁ (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨m, by omega⟩ ⟨m - 1, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def leftInDart₂ (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨m, by omega⟩ ⟨m + 1, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def bridgeDartLeft (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨m, by omega⟩ ⟨2 * m, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def bridgeDartRight (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨2 * m, by omega⟩ ⟨m, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def rightOutDart₁ (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def rightOutDart₂ (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart :=
  dumbbellDart c ⟨2 * m + 2 * n - 1, by omega⟩ ⟨2 * m, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private theorem star_single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι) (w : ι → ℂ) :
    star (Pi.single d (1 : ℂ)) ⬝ᵥ w = w d := by
  rw [dotProduct, Finset.sum_eq_single d]
  · simp
  · intro x _ hxd
    simp [hxd]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ d))

private theorem dumbbellSigned_arrival_overlap (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hleft :
      (((dumbbellSigned m n c).szegedyWalk α) ^ m).mulVec
          ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Pi.single (leftInDart₁ hm hn c) 1 + Pi.single (leftInDart₂ hm hn c) 1))
    (hright :
      (((dumbbellSigned m n c).szegedyWalk α) ^ (n - 1)).mulVec
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (Pi.single (rightOutDart₁ hm hn c) 1 + Pi.single (rightOutDart₂ hm hn c) 1)) =
        (dumbbellSigned m n c).vertexState ⟨2 * m + n, by omega⟩) :
    star ((dumbbellSigned m n c).vertexState ⟨2 * m + n, by omega⟩) ⬝ᵥ
        (((dumbbellSigned m n c).szegedyWalk α) ^ (m + 1 + n)).mulVec
          ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩) =
      (1 / 2 : ℂ) *
        ((dumbbellSigned m n c).szegedyWalk α
            (rightOutDart₁ hm hn c) (bridgeDartRight hm hn c) +
          (dumbbellSigned m n c).szegedyWalk α
            (rightOutDart₂ hm hn c) (bridgeDartRight hm hn c)) *
        ((dumbbellSigned m n c).szegedyWalk α
            (bridgeDartRight hm hn c) (leftInDart₁ hm hn c) +
          (dumbbellSigned m n c).szegedyWalk α
            (bridgeDartRight hm hn c) (leftInDart₂ hm hn c)) := by
  let S := dumbbellSigned m n c
  let dL₁ := leftInDart₁ hm hn c
  let dL₂ := leftInDart₂ hm hn c
  let b₂ := bridgeDartRight hm hn c
  let dR₁ := rightOutDart₁ hm hn c
  let dR₂ := rightOutDart₂ hm hn c
  let ψR : S.graph.Dart → ℂ :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Pi.single dR₁ 1 + Pi.single dR₂ 1)
  have hexp : m + 1 + n = (n - 1) + (1 + (1 + m)) := by omega
  rw [hexp, pow_add, ← Matrix.mulVec_mulVec, pow_add, ← Matrix.mulVec_mulVec,
    pow_add, pow_one, ← Matrix.mulVec_mulVec, ← hright]
  rw [SignedSimpleGraph.unitary_dotProduct_mulVec
    (S.szegedyWalk_pow_mem_unitaryGroup hα0 hα1 (n - 1)), hleft]
  set φ₁ : S.graph.Dart → ℂ :=
    (S.szegedyWalk α).mulVec ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Pi.single dL₁ 1 + Pi.single dL₂ 1))
  have hφ₁_apply : ∀ e : S.graph.Dart,
      φ₁ e = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (S.szegedyWalk α e dL₁ + S.szegedyWalk α e dL₂) := by
    intro e
    simp only [φ₁, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_single_one,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.col_apply]
  have hstep2 : ∀ f : S.graph.Dart, f.snd = ⟨2 * m, by omega⟩ →
      ((S.szegedyWalk α).mulVec φ₁) f = S.szegedyWalk α f b₂ * φ₁ b₂ := by
    intro f hfsnd
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single b₂ ?_ ?_
    · intro e _ heb
      by_cases hefst : e.fst = ⟨2 * m, by omega⟩
      · have hesnd : e.snd ≠ ⟨m, by omega⟩ := fun hs ↦
          heb (Dart.ext _ _ (Prod.ext hefst hs))
        have h1 : S.szegedyWalk α e dL₁ = 0 := by
          rw [S.szegedyWalk_apply]
          have hne : ¬ (e.snd = dL₁.fst) := hesnd
          simp [hne]
        have h2 : S.szegedyWalk α e dL₂ = 0 := by
          rw [S.szegedyWalk_apply]
          have hne : ¬ (e.snd = dL₂.fst) := hesnd
          simp [hne]
        rw [hφ₁_apply, h1, h2, add_zero, mul_zero, mul_zero]
      · have hne : ¬ (f.snd = e.fst) := fun h ↦ hefst (h.symm.trans hfsnd)
        have hU0 : S.szegedyWalk α f e = 0 := by
          rw [S.szegedyWalk_apply]
          simp [hne]
        rw [hU0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ b₂))
  have hdot :
      star ψR ⬝ᵥ (S.szegedyWalk α).mulVec φ₁ =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((S.szegedyWalk α).mulVec φ₁) dR₁ + ((S.szegedyWalk α).mulVec φ₁) dR₂) := by
    simp only [ψR, star_smul, star_add, smul_dotProduct, add_dotProduct,
      star_single_one_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  rw [hdot, hstep2 dR₁ rfl, hstep2 dR₂ rfl, hφ₁_apply]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination
    (S.szegedyWalk α dR₁ b₂ + S.szegedyWalk α dR₂ b₂) *
      (S.szegedyWalk α b₂ dL₁ + S.szegedyWalk α b₂ dL₂) * hsq

end BridgeOverlap

/-! ### Arrival-Time Scattering (`64 / 81`) on `Σ₁ = dumbbellAllPos m n` -/

section AllPosArrival

variable {m n : ℕ}

private theorem dumbbellAllPos_szegedyWalk_bridge_entry (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f e : (dumbbellAllPos m n).graph.Dart}
    (he : e.fst.val = m ∨ e.fst.val = 2 * m) (hsnd : f.snd = e.fst) (hne : e.symm ≠ f) :
    (dumbbellAllPos m n).szegedyWalk (1 / 2) f e = 2 / 3 := by
  have hfsymm : f.symm.fst.val = m ∨ f.symm.fst.val = 2 * m := by
    have hfst : f.symm.fst = e.fst := hsnd
    exact hfst ▸ he
  have hpe := (dumbbellAllPos_arcProb_junction hm hn he).1
  have hpf := (dumbbellAllPos_arcProb_junction hm hn hfsymm).1
  rw [(dumbbellAllPos m n).szegedyWalk_apply]
  simp only [hsnd, hne, ↓reduceIte, hpe, hpf, sub_zero]
  rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Exact junction back-scattering amplitude `(U_{1/2})_{e⁻¹, e} = -1 / 3` at `m` and `2m` on
`Σ₁ = dumbbellAllPos m n`. -/
theorem dumbbellAllPos_szegedyWalk_symm_eq (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e : (dumbbellAllPos m n).graph.Dart} (he : e.fst.val = m ∨ e.fst.val = 2 * m) :
    (dumbbellAllPos m n).szegedyWalk (1 / 2) e.symm e = -1 / 3 := by
  have hpe := (dumbbellAllPos_arcProb_junction hm hn he).1
  have hsnd : e.symm.snd = e.fst := rfl
  rw [(dumbbellAllPos m n).szegedyWalk_apply]
  simp only [hsnd, Dart.symm_symm, ↓reduceIte, hpe]
  rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Exact arrival-time transition amplitude `⟨2m + n | (U_{1/2})^{m + 1 + n} | 0⟩ = 8 / 9` on the
all-positive dumbbell graph `Σ₁ = dumbbellAllPos m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem dumbbellAllPos_arrival_inner (hm : 2 ≤ m) (hn : 2 ≤ n) :
    star ((dumbbellAllPos m n).vertexState ⟨2 * m + n, by omega⟩) ⬝ᵥ
        (((dumbbellAllPos m n).szegedyWalk (1 / 2)) ^ (m + 1 + n)).mulVec
          ((dumbbellAllPos m n).vertexState ⟨0, by omega⟩) =
      (8 / 9 : ℂ) := by
  rw [dumbbellSigned_arrival_overlap hm hn .pos (by norm_num) (by norm_num)
    (dumbbellSigned_szegedyWalk_pow_leftCycle hm hn .pos)
    (dumbbellSigned_szegedyWalk_pow_rightCycle hm hn .pos)]
  have h1 : (dumbbellAllPos m n).szegedyWalk (1 / 2)
      (rightOutDart₁ hm hn .pos) (bridgeDartRight hm hn .pos) = 2 / 3 := by
    refine dumbbellAllPos_szegedyWalk_bridge_entry hm hn (Or.inr rfl) rfl ?_
    intro h
    have := congrArg (fun d : (dumbbellAllPos m n).graph.Dart ↦ d.fst.val) h
    dsimp [bridgeDartRight, rightOutDart₁] at this
    omega
  have h2 : (dumbbellAllPos m n).szegedyWalk (1 / 2)
      (rightOutDart₂ hm hn .pos) (bridgeDartRight hm hn .pos) = 2 / 3 := by
    refine dumbbellAllPos_szegedyWalk_bridge_entry hm hn (Or.inr rfl) rfl ?_
    intro h
    have := congrArg (fun d : (dumbbellAllPos m n).graph.Dart ↦ d.fst.val) h
    dsimp [bridgeDartRight, rightOutDart₂] at this
    omega
  have h3 : (dumbbellAllPos m n).szegedyWalk (1 / 2)
      (bridgeDartRight hm hn .pos) (leftInDart₁ hm hn .pos) = 2 / 3 := by
    refine dumbbellAllPos_szegedyWalk_bridge_entry hm hn (Or.inl rfl) rfl ?_
    intro h
    have := congrArg (fun d : (dumbbellAllPos m n).graph.Dart ↦ d.fst.val) h
    dsimp [leftInDart₁, bridgeDartRight] at this
    omega
  have h4 : (dumbbellAllPos m n).szegedyWalk (1 / 2)
      (bridgeDartRight hm hn .pos) (leftInDart₂ hm hn .pos) = 2 / 3 := by
    refine dumbbellAllPos_szegedyWalk_bridge_entry hm hn (Or.inl rfl) rfl ?_
    intro h
    have := congrArg (fun d : (dumbbellAllPos m n).graph.Dart ↦ d.fst.val) h
    dsimp [leftInDart₂, bridgeDartRight] at this
    omega
  rw [h1, h2, h3, h4]
  norm_num

/-- Exact arrival-time state-transfer fidelity `64 / 81` from `0` to `2m + n` at `t = m + 1 + n`
on the all-positive dumbbell graph `Σ₁ = dumbbellAllPos m n`. -/
theorem dumbbellAllPos_stateFidelity_arrival (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellAllPos m n).stateFidelity (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) =
      64 / 81 := by
  rw [SignedSimpleGraph.stateFidelity_def, dumbbellAllPos_arrival_inner hm hn]
  norm_num

/-- Failure of Perfect State Transfer at arrival time `t = m + 1 + n` on
`Σ₁ = dumbbellAllPos m n`. -/
theorem dumbbellAllPos_not_hasPST_arrival (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ (dumbbellAllPos m n).HasPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) := by
  intro hpst
  have h1 := hpst.stateFidelity_eq_one
  rw [dumbbellAllPos_stateFidelity_arrival hm hn] at h1
  norm_num at h1

/-- Arrival-time state inequality `(U_{1/2})^{m + 1 + n} |0⟩ ≠ |2m + n⟩` on `Σ₁`. -/
theorem dumbbellAllPos_szegedyWalk_pow_source_ne (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (((dumbbellAllPos m n).szegedyWalk (1 / 2)) ^ (m + 1 + n)).mulVec
        ((dumbbellAllPos m n).vertexState ⟨0, by omega⟩) ≠
      (dumbbellAllPos m n).vertexState ⟨2 * m + n, by omega⟩ := by
  intro heq
  apply dumbbellAllPos_not_hasPST_arrival hm hn
  rw [SignedSimpleGraph.hasPST_iff]
  have hd0 : (dumbbellAllPos m n).graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hdt : (dumbbellAllPos m n).graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  refine ⟨by omega, by omega, 1, norm_one, ?_⟩
  rw [one_smul]
  exact heq

end AllPosArrival

/-! ### Global All-Time Non-PST on `Σ₁ = dumbbellAllPos m n` -/

section AllPosGlobalNonPST

variable {m n : ℕ}

/-- Integer matrix `B = 3 U_{1/2}` on `Σ₁ = dumbbellAllPos m n`. -/
private def allPosScaledWalk (m n : ℕ) :
    Matrix (dumbbellAllPos m n).graph.Dart (dumbbellAllPos m n).graph.Dart ℤ :=
  Matrix.of fun f e ↦
    if e.fst.val = m ∨ e.fst.val = 2 * m then
      if f.snd = e.fst then
        if e.symm = f then -1 else 2
      else 0
    else
      if f.snd = e.fst ∧ e.symm ≠ f then 3 else 0

private theorem allPosScaledWalk_cast_apply (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f e : (dumbbellAllPos m n).graph.Dart) :
    ((allPosScaledWalk m n f e : ℤ) : ℂ) =
      (3 : ℂ) * (dumbbellAllPos m n).szegedyWalk (1 / 2) f e := by
  dsimp only [allPosScaledWalk, Matrix.of_apply]
  rw [(dumbbellAllPos m n).szegedyWalk_apply]
  by_cases he : e.fst.val = m ∨ e.fst.val = 2 * m
  · simp only [he, ↓reduceIte]
    by_cases hsnd : f.snd = e.fst
    · have hfsymm : f.symm.fst.val = m ∨ f.symm.fst.val = 2 * m := by
        have hfst : f.symm.fst = e.fst := hsnd
        exact hfst ▸ he
      have hpe := (dumbbellAllPos_arcProb_junction hm hn he).1
      have hpf := (dumbbellAllPos_arcProb_junction hm hn hfsymm).1
      simp only [hsnd, ↓reduceIte, hpe, hpf]
      have hsq : (2 : ℂ) * (Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ) = 2 / 3 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hsq]
      by_cases hsymm : e.symm = f <;> simp [hsymm] <;> norm_num
    · simp [hsnd]
  · simp only [he, ↓reduceIte]
    obtain ⟨he1, he2⟩ := not_or.mp he
    by_cases hsnd : f.snd = e.fst
    · have hfsymm1 : f.symm.fst.val ≠ m := by
        have hfst : f.symm.fst = e.fst := hsnd
        exact hfst ▸ he1
      have hfsymm2 : f.symm.fst.val ≠ 2 * m := by
        have hfst : f.symm.fst = e.fst := hsnd
        exact hfst ▸ he2
      have hpe := dumbbellSigned_arcProb_of_ne_junctions hm hn .pos he1 he2
      have hpf := dumbbellSigned_arcProb_of_ne_junctions hm hn .pos hfsymm1 hfsymm2
      simp only [hsnd, true_and, ↓reduceIte, hpe, hpf]
      have hsq : (2 : ℂ) * (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hsq]
      by_cases hsymm : e.symm = f <;> simp [hsymm]
    · simp [hsnd]

private def allPosLeftWaveInt (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellAllPos m n).graph.Dart → ℤ :=
  Pi.single (leftInDart₁ hm hn .pos) 1 + Pi.single (leftInDart₂ hm hn .pos) 1

private theorem allPosScaledWalk_pow_mulVec (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (3 : ℂ) ^ k •
        ((((dumbbellAllPos m n).szegedyWalk (1 / 2)) ^ (m + k)).mulVec
          ((dumbbellAllPos m n).vertexState ⟨0, by omega⟩)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (fun d ↦ (((allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn)) d : ℂ)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, pow_zero, one_smul, pow_zero, Matrix.one_mulVec,
      dumbbellSigned_szegedyWalk_pow_leftCycle hm hn .pos]
    congr 1
    ext d
    simp [allPosLeftWaveInt, leftInDart₁, leftInDart₂, Pi.single_apply]
  | succ k ih =>
    have hexp : m + (k + 1) = (m + k) + 1 := by omega
    have hpowU : (dumbbellAllPos m n).szegedyWalk (1 / 2) ^ (m + (k + 1)) =
        (dumbbellAllPos m n).szegedyWalk (1 / 2) *
          (dumbbellAllPos m n).szegedyWalk (1 / 2) ^ (m + k) := by
      rw [hexp, pow_succ']
    have hpow3 : (3 : ℂ) ^ (k + 1) = (3 : ℂ) * (3 : ℂ) ^ k := pow_succ' (3 : ℂ) k
    rw [hpowU, hpow3, mul_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ih,
      Matrix.mulVec_smul, smul_comm]
    congr 1
    set zk : (dumbbellAllPos m n).graph.Dart → ℤ :=
      (allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn)
    have hB : (allPosScaledWalk m n ^ (k + 1)).mulVec (allPosLeftWaveInt hm hn) =
        (allPosScaledWalk m n).mulVec zk := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hB]
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← mul_assoc, ← allPosScaledWalk_cast_apply hm hn f e]

private theorem allPosScaledWalk_modThree_apply (f e : (dumbbellAllPos m n).graph.Dart) :
    ((allPosScaledWalk m n f e : ℤ) : ZMod 3) =
      if (e.fst.val = m ∨ e.fst.val = 2 * m) ∧ f.snd = e.fst then -1 else 0 := by
  dsimp only [allPosScaledWalk, Matrix.of_apply]
  split_ifs <;> first | rfl | tauto

private def activeBridgeDart (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (dumbbellAllPos m n).graph.Dart :=
  if k % 2 = 1 then bridgeDartRight hm hn .pos else bridgeDartLeft hm hn .pos

private theorem activeBridgeDart_fst (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (activeBridgeDart hm hn k).fst.val = m ∨ (activeBridgeDart hm hn k).fst.val = 2 * m := by
  unfold activeBridgeDart
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem snd_eq_activeBridgeDart_fst_iff (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ)
    {f : (dumbbellAllPos m n).graph.Dart} (hf : f.fst.val = m ∨ f.fst.val = 2 * m) :
    f.snd = (activeBridgeDart hm hn k).fst ↔ f = activeBridgeDart hm hn (k + 1) := by
  have hloop : f.fst ≠ f.snd := (dumbbellAllPos m n).graph.ne_of_adj f.adj
  unfold activeBridgeDart
  by_cases hodd : k % 2 = 1
  · have heven : (k + 1) % 2 ≠ 1 := by omega
    simp only [hodd, heven, ↓reduceIte]
    constructor
    · intro hsnd
      have hne2m : f.fst.val ≠ 2 * m := by
        intro h2m
        apply hloop
        exact Fin.ext (h2m.trans (congrArg Fin.val hsnd).symm)
      have hfm : f.fst = ⟨m, by omega⟩ := Fin.ext (hf.resolve_right hne2m)
      exact Dart.ext _ _ (Prod.ext hfm hsnd)
    · rintro rfl
      rfl
  · have hnext : (k + 1) % 2 = 1 := by omega
    simp only [hodd, hnext, ↓reduceIte]
    constructor
    · intro hsnd
      have hnem : f.fst.val ≠ m := by
        intro hm_eq
        apply hloop
        exact Fin.ext (hm_eq.trans (congrArg Fin.val hsnd).symm)
      have hf2m : f.fst = ⟨2 * m, by omega⟩ := Fin.ext (hf.resolve_left hnem)
      exact Dart.ext _ _ (Prod.ext hf2m hsnd)
    · rintro rfl
      rfl

private theorem allPosScaledWalk_bridge_modThree_invariant (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k →
      ((((allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn))
          (activeBridgeDart hm hn k) : ℤ) : ZMod 3) ≠ 0 ∧
      ∀ e : (dumbbellAllPos m n).graph.Dart,
        (e.fst.val = m ∨ e.fst.val = 2 * m) → e ≠ activeBridgeDart hm hn k →
          ((((allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn)) e : ℤ) : ZMod 3) =
            0 := by
  set B := allPosScaledWalk m n
  set y₀ := allPosLeftWaveInt hm hn
  intro k hk1
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have hact1 : activeBridgeDart hm hn 1 = bridgeDartRight hm hn .pos := rfl
      have hval : ∀ f : (dumbbellAllPos m n).graph.Dart,
          (f.fst.val = m ∨ f.fst.val = 2 * m) →
            ((((B ^ 1).mulVec y₀) f : ℤ) : ZMod 3) =
              if f = bridgeDartRight hm hn .pos then 1 else 0 := by
        intro f hf
        dsimp only [y₀, allPosLeftWaveInt]
        rw [pow_one, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        change (((B f (leftInDart₁ hm hn .pos) + B f (leftInDart₂ hm hn .pos)) : ℤ) : ZMod 3) = _
        rw [Int.cast_add, allPosScaledWalk_modThree_apply, allPosScaledWalk_modThree_apply]
        have hd1 : (leftInDart₁ hm hn .pos).fst.val = m ∨
            (leftInDart₁ hm hn .pos).fst.val = 2 * m := Or.inl rfl
        have hd2 : (leftInDart₂ hm hn .pos).fst.val = m ∨
            (leftInDart₂ hm hn .pos).fst.val = 2 * m := Or.inl rfl
        have hsnd_iff : f.snd = ⟨m, by omega⟩ ↔ f = bridgeDartRight hm hn .pos := by
          have := snd_eq_activeBridgeDart_fst_iff hm hn 0 hf
          simpa [activeBridgeDart, bridgeDartLeft] using this
        have hs1 : f.snd = (leftInDart₁ hm hn .pos).fst ↔
            f = bridgeDartRight hm hn .pos := hsnd_iff
        have hs2 : f.snd = (leftInDart₂ hm hn .pos).fst ↔
            f = bridgeDartRight hm hn .pos := hsnd_iff
        simp only [hd1, hd2, true_and, hs1, hs2]
        by_cases hfb : f = bridgeDartRight hm hn .pos
        · simp only [hfb, ↓reduceIte]
          exact (by decide : (-1 : ZMod 3) + -1 = 1)
        · simp [hfb]
      refine ⟨?_, ?_⟩
      · rw [hact1, hval _ (Or.inr rfl)]
        simp
      · intro e he hne
        rw [hact1] at hne
        rw [hval e he]
        simp [hne]
    · obtain ⟨ih_nz, ih_zero⟩ := ih (by omega)
      have hstep : ∀ f : (dumbbellAllPos m n).graph.Dart,
          (f.fst.val = m ∨ f.fst.val = 2 * m) →
            ((((B ^ (j + 1)).mulVec y₀) f : ℤ) : ZMod 3) =
              if f = activeBridgeDart hm hn (j + 1) then
                -((((B ^ j).mulVec y₀) (activeBridgeDart hm hn j) : ℤ) : ZMod 3)
              else 0 := by
        intro f hf
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Int.cast_sum]
        have hsum :
            ∑ e : (dumbbellAllPos m n).graph.Dart,
                ((B f e * ((B ^ j).mulVec y₀) e : ℤ) : ZMod 3) =
              ((B f (activeBridgeDart hm hn j) : ℤ) : ZMod 3) *
                ((((B ^ j).mulVec y₀) (activeBridgeDart hm hn j) : ℤ) : ZMod 3) := by
          rw [Finset.sum_eq_single (activeBridgeDart hm hn j)]
          · exact Int.cast_mul _ _
          · intro e _ hne
            rw [Int.cast_mul]
            by_cases he : e.fst.val = m ∨ e.fst.val = 2 * m
            · rw [ih_zero e he hne, mul_zero]
            · rw [allPosScaledWalk_modThree_apply]
              simp [he]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum, allPosScaledWalk_modThree_apply]
        have hact := activeBridgeDart_fst hm hn j
        have hsnd := snd_eq_activeBridgeDart_fst_iff hm hn j hf
        simp only [hact, true_and, hsnd]
        by_cases hfeq : f = activeBridgeDart hm hn (j + 1)
        · simp [hfeq]
        · simp [hfeq]
      refine ⟨?_, ?_⟩
      · rw [hstep _ (activeBridgeDart_fst hm hn (j + 1))]
        simp [ih_nz]
      · intro e he hne
        rw [hstep e he]
        simp [hne]

/-- At every discrete time `t : ℕ`, `Σ₁ = dumbbellAllPos m n` fails to have Perfect State Transfer
from `0` to `2m + n` at bias `α = 1 / 2`. -/
theorem dumbbellAllPos_not_hasPST (hm : 2 ≤ m) (hn : 2 ≤ n) (t : ℕ) :
    ¬ (dumbbellAllPos m n).HasPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ t := by
  set S := dumbbellAllPos m n
  by_cases ht0 : t = 0
  · subst ht0
    intro hpst
    have h1 := hpst.stateFidelity_eq_one
    have h0 : S.stateFidelity (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ 0 = 0 := by
      rw [SignedSimpleGraph.stateFidelity_def, pow_zero, Matrix.one_mulVec,
        S.dotProduct_star_vertexState_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
      norm_num
    linarith
  · by_cases htm : t ≤ m
    · intro hpst
      rw [SignedSimpleGraph.hasPST_iff] at hpst
      rcases hpst with ⟨_, _, z, hz, heq⟩
      have ht1 : 1 ≤ t := by omega
      rw [dumbbellSigned_szegedyWalk_pow_leftCycle_step hm hn .pos ht1 htm] at heq
      have hd_adj :
          (dumbbellEvenGraph m n).Adj ⟨2 * m + n, by omega⟩ ⟨2 * m + n - 1, by omega⟩ := by
        rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      let d_tgt : S.graph.Dart :=
        dumbbellDart .pos ⟨2 * m + n, by omega⟩ ⟨2 * m + n - 1, by omega⟩ hd_adj
      have heval := congrFun heq d_tgt
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul] at heval
      have hne1 : ¬ (d_tgt = dumbbellDart .pos ⟨t, by omega⟩ ⟨t - 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) := by
        intro h
        have := congrArg (fun d : S.graph.Dart ↦ d.fst.val) h
        dsimp [d_tgt] at this
        omega
      have hne2 : ¬ (d_tgt = dumbbellDart .pos ⟨2 * m - t, by omega⟩
          ⟨(2 * m - (t - 1)) % (2 * m),
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
          (by
            rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only
            by_cases hk_eq : t = 1
            · subst hk_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega)) := by
        intro h
        have := congrArg (fun d : S.graph.Dart ↦ d.fst.val) h
        dsimp [d_tgt] at this
        omega
      simp only [hne1, hne2, ↓reduceIte, add_zero, mul_zero] at heval
      have hdeg_tgt : S.graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      have hvs_nz : S.vertexState ⟨2 * m + n, by omega⟩ d_tgt ≠ 0 := by
        rw [SignedSimpleGraph.vertexState_apply, S.card_outgoingDarts, hdeg_tgt]
        have hfst : d_tgt.fst = ⟨2 * m + n, by omega⟩ := rfl
        simp only [hfst, ↓reduceIte, Nat.cast_ofNat, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
        positivity
      have hz_nz : z ≠ 0 := by
        intro hz0; rw [hz0, norm_zero] at hz; norm_num at hz
      exact mul_ne_zero hz_nz hvs_nz heval.symm
    · intro hpst
      rw [SignedSimpleGraph.hasPST_iff] at hpst
      rcases hpst with ⟨_, _, z, _, heq⟩
      set k := t - m
      have hk1 : 1 ≤ k := by omega
      have htk : t = m + k := by omega
      rw [htk] at heq
      have hscaled := congrFun (allPosScaledWalk_pow_mulVec hm hn k) (activeBridgeDart hm hn k)
      rw [heq] at hscaled
      have hrhs_zero :
          ((3 : ℂ) ^ k • (z • S.vertexState ⟨2 * m + n, by omega⟩))
            (activeBridgeDart hm hn k) = 0 := by
        simp only [Pi.smul_apply, SignedSimpleGraph.vertexState_apply]
        have hact := activeBridgeDart_fst hm hn k
        have hne : (activeBridgeDart hm hn k).fst ≠ ⟨2 * m + n, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          rcases hact with hm_eq | h2m_eq <;> dsimp at hv <;> omega
        simp [hne]
      rw [hrhs_zero] at hscaled
      have hmod_nz := (allPosScaledWalk_bridge_modThree_invariant hm hn k hk1).1
      have hint_nz :
          ((allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn))
            (activeBridgeDart hm hn k) ≠ 0 := by
        intro h0
        apply hmod_nz
        rw [h0, Int.cast_zero]
      have hcast_nz :
          ((((allPosScaledWalk m n ^ k).mulVec (allPosLeftWaveInt hm hn))
            (activeBridgeDart hm hn k) : ℤ) : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr hint_nz
      have hsqrt_nz : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
        positivity
      exact mul_ne_zero hsqrt_nz hcast_nz hscaled.symm

/-- Global non-existence of Perfect State Transfer across all discrete times `t : ℕ` on the
all-positive dumbbell graph `Σ₁ = dumbbellAllPos m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem dumbbellAllPos_not_admitsPST {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ (dumbbellAllPos m n).AdmitsPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ := by
  rw [SignedSimpleGraph.admitsPST_iff]
  rintro ⟨t, hpst⟩
  exact dumbbellAllPos_not_hasPST hm hn t hpst

end AllPosGlobalNonPST

/-! ### General Bias `α ∈ [0, 1]` Arrival-Time Fidelity on `Σ₂ = dumbbellNegBridge m n` -/

section NegBridgeGeneralBias

variable {m n : ℕ}

private theorem dumbbellNegBridge_arcProb_of_ne_junctions_all_alpha (hm : 2 ≤ m) (hn : 2 ≤ n)
    (α : ℝ) {e : (dumbbellNegBridge m n).graph.Dart}
    (hem : e.fst.val ≠ m) (he2m : e.fst.val ≠ 2 * m) :
    (dumbbellNegBridge m n).arcProb α e = 1 / 2 := by
  have hneg : (dumbbellNegBridge m n).negOutDeg e.fst = 0 := by
    rw [(dumbbellNegBridge m n).negOutDeg_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro v _
    simp only [dumbbellSigned_sign_pair]
    have hnot : ¬ ((e.fst.val = m ∧ v.val = 2 * m) ∨ (e.fst.val = 2 * m ∧ v.val = m)) := by
      omega
    simp [hnot]
  have hdeg : (dumbbellEvenGraph m n).degree e.fst = 2 :=
    dumbbellEvenGraph_degree_of_ne_junctions hm hn hem he2m
  have hsum := (dumbbellNegBridge m n).posOutDeg_add_negOutDeg e.fst
  rw [dumbbellSigned_degree, hdeg, hneg, add_zero] at hsum
  rw [SignedSimpleGraph.arcProb_def, hneg, hsum]
  norm_num

private theorem dumbbellNegBridge_szegedyWalk_col_eq_half (hm : 2 ≤ m) (hn : 2 ≤ n) (α : ℝ)
    {e : (dumbbellNegBridge m n).graph.Dart} (hem : e.fst.val ≠ m) (he2m : e.fst.val ≠ 2 * m)
    (f : (dumbbellNegBridge m n).graph.Dart) :
    (dumbbellNegBridge m n).szegedyWalk α f e =
      (dumbbellNegBridge m n).szegedyWalk (1 / 2) f e := by
  rw [(dumbbellNegBridge m n).szegedyWalk_apply, (dumbbellNegBridge m n).szegedyWalk_apply]
  by_cases hsnd : f.snd = e.fst
  · have hfs1 : f.symm.fst.val ≠ m := by
      have hfst : f.symm.fst = e.fst := hsnd
      exact hfst ▸ hem
    have hfs2 : f.symm.fst.val ≠ 2 * m := by
      have hfst : f.symm.fst = e.fst := hsnd
      exact hfst ▸ he2m
    rw [dumbbellNegBridge_arcProb_of_ne_junctions_all_alpha hm hn α hem he2m,
      dumbbellNegBridge_arcProb_of_ne_junctions_all_alpha hm hn (1 / 2) hem he2m,
      dumbbellNegBridge_arcProb_of_ne_junctions_all_alpha hm hn α hfs1 hfs2,
      dumbbellNegBridge_arcProb_of_ne_junctions_all_alpha hm hn (1 / 2) hfs1 hfs2]
  · simp [hsnd]

private theorem dumbbellNegBridge_szegedyWalk_mulVec_eq_half_of_support (hm : 2 ≤ m) (hn : 2 ≤ n)
    (α : ℝ) {ψ : (dumbbellNegBridge m n).graph.Dart → ℂ}
    (hψ : ∀ e : (dumbbellNegBridge m n).graph.Dart,
      (e.fst.val = m ∨ e.fst.val = 2 * m) → ψ e = 0) :
    ((dumbbellNegBridge m n).szegedyWalk α).mulVec ψ =
      ((dumbbellNegBridge m n).szegedyWalk (1 / 2)).mulVec ψ := by
  ext f
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.fst.val = m ∨ e.fst.val = 2 * m
  · rw [hψ e he, mul_zero, mul_zero]
  · obtain ⟨he1, he2⟩ := not_or.mp he
    rw [dumbbellNegBridge_szegedyWalk_col_eq_half hm hn α he1 he2 f]

private theorem dumbbellNegBridge_szegedyWalk_pow_leftCycle_alpha (hm : 2 ≤ m) (hn : 2 ≤ n)
    (α : ℝ) :
    (((dumbbellNegBridge m n).szegedyWalk α) ^ m).mulVec
        ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single (leftInDart₁ hm hn .neg) 1 + Pi.single (leftInDart₂ hm hn .neg) 1) := by
  suffices h : ∀ r : ℕ, r ≤ m →
      (((dumbbellNegBridge m n).szegedyWalk α) ^ r).mulVec
          ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
        (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ r).mulVec
          ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) by
    rw [h m le_rfl]
    exact dumbbellSigned_szegedyWalk_pow_leftCycle hm hn .neg
  intro r hrm
  induction r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), pow_succ', ← Matrix.mulVec_mulVec]
    refine dumbbellNegBridge_szegedyWalk_mulVec_eq_half_of_support hm hn α ?_
    intro e he
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_zero, Matrix.one_mulVec, SignedSimpleGraph.vertexState_apply]
      have hne : e.fst ≠ ⟨0, by omega⟩ := by
        intro h0
        have hv := congrArg Fin.val h0
        rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
      simp [hne]
    · rw [dumbbellSigned_szegedyWalk_pow_leftCycle_step hm hn .neg (by omega) (by omega)]
      have hne1 : e ≠ dumbbellDart .neg ⟨j, by omega⟩ ⟨j - 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega) := by
        intro h
        have hv := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
        rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
      have hne2 : e ≠ dumbbellDart .neg ⟨2 * m - j, by omega⟩
          ⟨(2 * m - (j - 1)) % (2 * m),
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
          (by
            rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only
            by_cases hk_eq : j = 1
            · subst hk_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega) := by
        intro h
        have hv := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
        rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
      simp [hne1, hne2]

private theorem dumbbellNegBridge_szegedyWalk_pow_rightCycle_alpha (hm : 2 ≤ m) (hn : 2 ≤ n)
    (α : ℝ) :
    (((dumbbellNegBridge m n).szegedyWalk α) ^ (n - 1)).mulVec
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Pi.single (rightOutDart₁ hm hn .neg) 1 + Pi.single (rightOutDart₂ hm hn .neg) 1)) =
      (dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩ := by
  set ψR : (dumbbellNegBridge m n).graph.Dart → ℂ :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (Pi.single (rightOutDart₁ hm hn .neg) 1 + Pi.single (rightOutDart₂ hm hn .neg) 1)
  suffices h : ∀ r : ℕ, r ≤ n - 1 →
      (((dumbbellNegBridge m n).szegedyWalk α) ^ r).mulVec ψR =
        (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ r).mulVec ψR by
    rw [h (n - 1) le_rfl]
    exact dumbbellSigned_szegedyWalk_pow_rightCycle hm hn .neg
  intro r hrn
  induction r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), pow_succ', ← Matrix.mulVec_mulVec]
    refine dumbbellNegBridge_szegedyWalk_mulVec_eq_half_of_support hm hn α ?_
    intro e he
    have hj_step := dumbbellSigned_szegedyWalk_pow_rightCycle_step hm hn .neg
      (k := j + 1) (by omega) (by omega)
    conv_lhs => rw [show j = j + 1 - 1 by omega]
    dsimp only [ψR, rightOutDart₁, rightOutDart₂]
    rw [hj_step]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with h1 h2 h2
    · exfalso
      have hv := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h1
      rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
    · exfalso
      have hv := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h1
      rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
    · exfalso
      have hv := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h2
      rcases he with hm_eq | h2m_eq <;> dsimp at hv <;> omega
    · simp

private theorem dumbbellNegBridge_arcProb_leftJunction_alpha (hm : 2 ≤ m) (hn : 2 ≤ n) (α : ℝ) :
    (dumbbellNegBridge m n).arcProb α (leftInDart₁ hm hn .neg) = α / 2 ∧
      (dumbbellNegBridge m n).arcProb α (leftInDart₂ hm hn .neg) = α / 2 ∧
      (dumbbellNegBridge m n).arcProb α (bridgeDartLeft hm hn .neg) = 1 - α := by
  rcases dumbbellNegBridge_outDeg_leftJunction hm hn with ⟨hp, hng⟩
  dsimp only [leftInDart₁, leftInDart₂, bridgeDartLeft]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [dumbbellDart_eq_mk, SignedSimpleGraph.arcProb_def]
    simp only [hp, hng, SignedSimpleGraph.dartSign_mk, dumbbellSigned_sign_pair]
    split_ifs <;> first | tauto | omega | norm_num

private theorem dumbbellNegBridge_arcProb_rightJunction_alpha (hm : 2 ≤ m) (hn : 2 ≤ n) (α : ℝ) :
    (dumbbellNegBridge m n).arcProb α (rightOutDart₁ hm hn .neg).symm = α / 2 ∧
      (dumbbellNegBridge m n).arcProb α (rightOutDart₂ hm hn .neg).symm = α / 2 ∧
      (dumbbellNegBridge m n).arcProb α (bridgeDartRight hm hn .neg) = 1 - α := by
  rcases dumbbellNegBridge_outDeg_rightJunction hm hn with ⟨hp, hng⟩
  have hsymm1 : (rightOutDart₁ hm hn .neg).symm =
      dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩
        (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega) := rfl
  have hsymm2 : (rightOutDart₂ hm hn .neg).symm =
      dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨2 * m + 2 * n - 1, by omega⟩
        (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega) := rfl
  rw [hsymm1, hsymm2]
  dsimp only [bridgeDartRight]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [dumbbellDart_eq_mk, SignedSimpleGraph.arcProb_def]
    simp only [hp, hng, SignedSimpleGraph.dartSign_mk, dumbbellSigned_sign_pair]
    split_ifs <;> first | tauto | omega | norm_num

/-- Exact arrival-time transition amplitude `⟨2m + n | (U_α)^{m + 1 + n} | 0⟩ = 4 α (1 - α)` on
`Σ₂ = dumbbellNegBridge m n` (`2 ≤ m`, `2 ≤ n`) for all `α ∈ [0, 1]`. -/
theorem dumbbellNegBridge_arrival_inner (hm : 2 ≤ m) (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    star ((dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩) ⬝ᵥ
        (((dumbbellNegBridge m n).szegedyWalk α) ^ (m + 1 + n)).mulVec
          ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
      ((4 * α * (1 - α) : ℝ) : ℂ) := by
  rw [dumbbellSigned_arrival_overlap hm hn .neg hα0 hα1
    (dumbbellNegBridge_szegedyWalk_pow_leftCycle_alpha hm hn α)
    (dumbbellNegBridge_szegedyWalk_pow_rightCycle_alpha hm hn α)]
  rcases dumbbellNegBridge_arcProb_leftJunction_alpha hm hn α with ⟨hpL1, hpL2, hpBL⟩
  rcases dumbbellNegBridge_arcProb_rightJunction_alpha hm hn α with ⟨hpR1, hpR2, hpBR⟩
  have hb_symm : (bridgeDartRight hm hn .neg).symm = bridgeDartLeft hm hn .neg := rfl
  have h1 : (dumbbellNegBridge m n).szegedyWalk α
      (rightOutDart₁ hm hn .neg) (bridgeDartRight hm hn .neg) =
      (2 : ℂ) * (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (α / 2) : ℂ) := by
    rw [(dumbbellNegBridge m n).szegedyWalk_apply]
    have hsnd : (rightOutDart₁ hm hn .neg).snd = (bridgeDartRight hm hn .neg).fst := rfl
    have hne : ¬ ((bridgeDartRight hm hn .neg).symm = rightOutDart₁ hm hn .neg) := by
      intro h
      have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
      dsimp [bridgeDartRight, rightOutDart₁] at this
      omega
    simp [hsnd, hne, hpBR, hpR1]
  have h2 : (dumbbellNegBridge m n).szegedyWalk α
      (rightOutDart₂ hm hn .neg) (bridgeDartRight hm hn .neg) =
      (2 : ℂ) * (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (α / 2) : ℂ) := by
    rw [(dumbbellNegBridge m n).szegedyWalk_apply]
    have hsnd : (rightOutDart₂ hm hn .neg).snd = (bridgeDartRight hm hn .neg).fst := rfl
    have hne : ¬ ((bridgeDartRight hm hn .neg).symm = rightOutDart₂ hm hn .neg) := by
      intro h
      have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
      dsimp [bridgeDartRight, rightOutDart₂] at this
      omega
    simp [hsnd, hne, hpBR, hpR2]
  have h3 : (dumbbellNegBridge m n).szegedyWalk α
      (bridgeDartRight hm hn .neg) (leftInDart₁ hm hn .neg) =
      (2 : ℂ) * (Real.sqrt (α / 2) : ℂ) * (Real.sqrt (1 - α) : ℂ) := by
    rw [(dumbbellNegBridge m n).szegedyWalk_apply]
    have hsnd : (bridgeDartRight hm hn .neg).snd = (leftInDart₁ hm hn .neg).fst := rfl
    have hne : ¬ ((leftInDart₁ hm hn .neg).symm = bridgeDartRight hm hn .neg) := by
      intro h
      have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
      dsimp [leftInDart₁, bridgeDartRight] at this
      omega
    simp [hsnd, hne, hb_symm, hpL1, hpBL]
  have h4 : (dumbbellNegBridge m n).szegedyWalk α
      (bridgeDartRight hm hn .neg) (leftInDart₂ hm hn .neg) =
      (2 : ℂ) * (Real.sqrt (α / 2) : ℂ) * (Real.sqrt (1 - α) : ℂ) := by
    rw [(dumbbellNegBridge m n).szegedyWalk_apply]
    have hsnd : (bridgeDartRight hm hn .neg).snd = (leftInDart₂ hm hn .neg).fst := rfl
    have hne : ¬ ((leftInDart₂ hm hn .neg).symm = bridgeDartRight hm hn .neg) := by
      intro h
      have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
      dsimp [leftInDart₂, bridgeDartRight] at this
      omega
    simp [hsnd, hne, hb_symm, hpL2, hpBL]
  rw [h1, h2, h3, h4]
  have hsq1 : (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (1 - α) : ℂ) = ((1 - α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsq2 : (Real.sqrt (α / 2) : ℂ) * (Real.sqrt (α / 2) : ℂ) = ((α / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast at hsq1 hsq2 ⊢
  linear_combination
    (8 : ℂ) * (Real.sqrt (α / 2) : ℂ) * (Real.sqrt (α / 2) : ℂ) * hsq1 +
      (8 : ℂ) * ((1 : ℂ) - α) * hsq2

/-- Exact arrival-time state-transfer fidelity `F_{0 → 2m + n}(m + 1 + n; α) = 16 α² (1 - α)²` on
`Σ₂ = dumbbellNegBridge m n` (`2 ≤ m`, `2 ≤ n`) for all `α ∈ [0, 1]`. -/
theorem dumbbellNegBridge_stateFidelity_arrival {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (dumbbellNegBridge m n).stateFidelity α ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) =
      16 * α ^ 2 * (1 - α) ^ 2 := by
  rw [SignedSimpleGraph.stateFidelity_def, dumbbellNegBridge_arrival_inner hm hn hα0 hα1,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- On `Σ₂ = dumbbellNegBridge m n` (`2 ≤ m`, `2 ≤ n`) with `α ∈ [0, 1]`, Perfect State Transfer
at arrival time `m + 1 + n` occurs if and only if `α = 1 / 2`. -/
theorem dumbbellNegBridge_hasPST_arrival_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (dumbbellNegBridge m n).HasPST α ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) ↔
      α = 1 / 2 := by
  have hd0 : (dumbbellNegBridge m n).graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hdt : (dumbbellNegBridge m n).graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  rw [(dumbbellNegBridge m n).hasPST_iff_stateFidelity_eq_one hα0 hα1 (by omega) (by omega),
    dumbbellNegBridge_stateFidelity_arrival hm hn hα0 hα1]
  constructor
  · intro hfid
    have hident : 1 - 16 * α ^ 2 * (1 - α) ^ 2 = (2 * α - 1) ^ 2 * (1 + 4 * α * (1 - α)) := by
      ring
    have hpos : 0 < 1 + 4 * α * (1 - α) := by nlinarith
    have hsq0 : (2 * α - 1) ^ 2 = 0 := by nlinarith
    have hlin : 2 * α - 1 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · rintro rfl
    norm_num

/-- On `Σ₂ = dumbbellNegBridge m n` (`2 ≤ m`, `2 ≤ n`), the single-pass arrival-time fidelity
exceeds the classical teleportation threshold `2 / 3` throughout `α ∈ [3 / 10, 7 / 10]`. -/
theorem dumbbellNegBridge_stateFidelity_gt_two_thirds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {α : ℝ} (hα_lo : 3 / 10 ≤ α) (hα_hi : α ≤ 7 / 10) :
    2 / 3 <
      (dumbbellNegBridge m n).stateFidelity α ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
        (m + 1 + n) := by
  rw [dumbbellNegBridge_stateFidelity_arrival hm hn (by linarith) (by linarith)]
  have hident : 16 * α ^ 2 * (1 - α) ^ 2 = (1 - (2 * α - 1) ^ 2) ^ 2 := by ring
  rw [hident]
  have hsq : (2 * α - 1) ^ 2 ≤ (2 / 5) ^ 2 := by nlinarith
  have hbase : 21 / 25 ≤ 1 - (2 * α - 1) ^ 2 := by linarith
  nlinarith

/-- Specialization to `dumbbellD406` (`D_{4, 0, 6}`, `m = 2`, `n = 3`): exact fidelity
`16 α² (1 - α)²` from vertex `0` to vertex `7` at arrival time `t = 6` for all `α ∈ [0, 1]`. -/
theorem dumbbellD406_stateFidelity_arrival {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    dumbbellD406.stateFidelity α 0 7 6 = 16 * α ^ 2 * (1 - α) ^ 2 :=
  dumbbellNegBridge_stateFidelity_arrival (m := 2) (n := 3) (by omega) (by omega) hα0 hα1

/-- On `dumbbellD406` (`D_{4, 0, 6}`), Perfect State Transfer from vertex `0` to vertex `7` at
arrival time `t = 6` occurs if and only if `α = 1 / 2`. -/
theorem dumbbellD406_hasPST_six_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    dumbbellD406.HasPST α 0 7 6 ↔ α = 1 / 2 :=
  dumbbellNegBridge_hasPST_arrival_iff (m := 2) (n := 3) (by omega) (by omega) hα0 hα1

/-- On `dumbbellD406` (`D_{4, 0, 6}`), the arrival-time fidelity at `t = 6` exceeds `2 / 3` for
all `α ∈ [3 / 10, 7 / 10]` (reaching `441 / 625 = 0.7056 > 2 / 3` at the endpoints). -/
theorem dumbbellD406_stateFidelity_gt_two_thirds {α : ℝ}
    (hα_lo : 3 / 10 ≤ α) (hα_hi : α ≤ 7 / 10) :
    2 / 3 < dumbbellD406.stateFidelity α 0 7 6 :=
  dumbbellNegBridge_stateFidelity_gt_two_thirds (m := 2) (n := 3) (by omega) (by omega)
    hα_lo hα_hi

/-- At `α = 1 / 4`, single-pass arrival-time (`t = 6`) fidelity on `dumbbellD406` is
`9 / 16 = 0.5625 < 2 / 3`. -/
theorem dumbbellD406_stateFidelity_quarter_six :
    dumbbellD406.stateFidelity (1 / 4) 0 7 6 = 9 / 16 ∧
      dumbbellD406.stateFidelity (1 / 4) 0 7 6 < 2 / 3 := by
  have h := dumbbellD406_stateFidelity_arrival (α := 1 / 4) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

end NegBridgeGeneralBias

/-! ### Effect of Bridge Sign and Reconfigurable Topological Switch `QuantumRouter` -/

section SwitchRouter

/-- Effect of the bridge sign on `D_{2m, 0, 2n}` (`2 ≤ m`, `2 ≤ n`) at bias `α = 1 / 2`: the
negative-bridge dumbbell graph `Σ₂ = dumbbellNegBridge m n` exhibits Perfect State Transfer
between `0` and `2m + n` at time `t = m + 1 + n`, whereas the all-positive dumbbell graph
`Σ₁ = dumbbellAllPos m n` does not admit Perfect State Transfer at any time. -/
theorem dumbbell_effect_of_sign {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).HasPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) ∧
      ¬ (dumbbellAllPos m n).AdmitsPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ :=
  ⟨dumbbellNegBridge_hasPST hm hn, dumbbellAllPos_not_admitsPST hm hn⟩

private def dumbbellDartEquiv (m n : ℕ) (c : Graph.Sign) :
    (dumbbellSigned m n c).graph.Dart ≃ (dumbbellEvenGraph m n).Dart where
  toFun d := ⟨d.toProd, (dumbbellSigned_adj_iff m n c d.fst d.snd).mp d.adj⟩
  invFun d := ⟨d.toProd, (dumbbellSigned_adj_iff m n c d.fst d.snd).mpr d.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def dumbbellLpEquiv (m n : ℕ) (c : Graph.Sign) :
    EuclideanSpace ℂ (dumbbellSigned m n c).graph.Dart ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (dumbbellEvenGraph m n).Dart where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun d ↦ ψ.ofLp ((dumbbellDartEquiv m n c).symm d))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun d ↦ ψ.ofLp (dumbbellDartEquiv m n c d))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (dumbbellDartEquiv m n c).symm (fun d ↦ ‖ψ.ofLp d‖ ^ 2)

private theorem conj_pow_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (f : E ≃ₗᵢ[ℂ] E) (t : ℕ) (x : E) :
    (((e.symm.trans (f.trans e)).toLinearMap ^ t) (e x)) = e ((f.toLinearMap ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    change (e.symm.trans (f.trans e)) (((e.symm.trans (f.trans e)).toLinearMap ^ t) (e x)) =
      e (f ((f.toLinearMap ^ t) x))
    rw [ih]
    simp

private theorem dumbbellLpEquiv_vertexState (m n : ℕ) (c : Graph.Sign)
    (u : Fin (2 * m + 2 * n)) :
    dumbbellLpEquiv m n c (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState u)) =
      dumbbellLpEquiv m n .neg (WithLp.toLp 2 ((dumbbellNegBridge m n).vertexState u)) := by
  ext d
  change (dumbbellSigned m n c).vertexState u ((dumbbellDartEquiv m n c).symm d) =
    (dumbbellNegBridge m n).vertexState u ((dumbbellDartEquiv m n .neg).symm d)
  rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.vertexState_apply,
    (dumbbellSigned m n c).card_outgoingDarts, (dumbbellNegBridge m n).card_outgoingDarts,
    dumbbellSigned_degree, dumbbellSigned_degree]
  rfl

/-- Sign-controlled topological quantum switch router on `dumbbellEvenGraph m n`
(`D_{2m, 0, 2n}`), parameterized by the bridge sign `c : Graph.Sign` (`.neg` for transmission
mode and `.pos` for optical-delay / blocking mode) at bias `α = 1 / 2`, routing from port `0`
to antipodal exit port `2m + n`. -/
def dumbbellSwitchRouter {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    QuantumRouter (EuclideanSpace ℂ (dumbbellEvenGraph m n).Dart) Graph.Sign Unit where
  source :=
    dumbbellLpEquiv m n .neg (WithLp.toLp 2 ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩))
  norm_source := by
    rw [(dumbbellLpEquiv m n .neg).norm_map]
    refine (dumbbellNegBridge m n).norm_toLp_vertexState ?_
    rw [dumbbellSigned_degree, dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)]
    norm_num
  dest _ :=
    dumbbellLpEquiv m n .neg
      (WithLp.toLp 2 ((dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩))
  orthonormal_dest :=
    ⟨fun _ ↦ by
        rw [(dumbbellLpEquiv m n .neg).norm_map]
        refine (dumbbellNegBridge m n).norm_toLp_vertexState ?_
        rw [dumbbellSigned_degree,
          dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
            (by dsimp; omega) (by dsimp; omega)]
        norm_num,
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  evol c :=
    (dumbbellLpEquiv m n c).symm.trans
      (((dumbbellSigned m n c).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num)).trans
        (dumbbellLpEquiv m n c))

/-- Explicit entrywise characterization of `(dumbbellSwitchRouter hm hn).source`. -/
theorem dumbbellSwitchRouter_source_ofLp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) (d : (dumbbellEvenGraph m n).Dart) :
    ((dumbbellSwitchRouter hm hn).source).ofLp d =
      (dumbbellSigned m n c).vertexState ⟨0, by omega⟩
        ⟨d.toProd, (dumbbellSigned_adj_iff m n c d.fst d.snd).mpr d.adj⟩ := by
  have hsrc := (dumbbellLpEquiv_vertexState m n c ⟨0, by omega⟩).symm
  exact congrFun (congrArg WithLp.ofLp hsrc) d

/-- Explicit entrywise characterization of `(dumbbellSwitchRouter hm hn).dest k`. -/
theorem dumbbellSwitchRouter_dest_ofLp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) (k : Unit) (d : (dumbbellEvenGraph m n).Dart) :
    ((dumbbellSwitchRouter hm hn).dest k).ofLp d =
      (dumbbellSigned m n c).vertexState ⟨2 * m + n, by omega⟩
        ⟨d.toProd, (dumbbellSigned_adj_iff m n c d.fst d.snd).mpr d.adj⟩ := by
  have hdst := (dumbbellLpEquiv_vertexState m n c ⟨2 * m + n, by omega⟩).symm
  exact congrFun (congrArg WithLp.ofLp hdst) d

/-- Explicit characterization of the `t`-step evolved state of `dumbbellSwitchRouter` on
`(dumbbellEvenGraph m n).Dart`. -/
theorem dumbbellSwitchRouter_evolvedSource_ofLp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) (t : ℕ) (d : (dumbbellEvenGraph m n).Dart) :
    ((dumbbellSwitchRouter hm hn).evolvedSource c t).ofLp d =
      (((dumbbellSigned m n c).szegedyWalk (1 / 2)) ^ t).mulVec
        ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩)
        ⟨d.toProd, (dumbbellSigned_adj_iff m n c d.fst d.snd).mpr d.adj⟩ := by
  rw [QuantumRouter.evolvedSource_def]
  have hsrc : (dumbbellSwitchRouter hm hn).source =
      dumbbellLpEquiv m n c
        (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩)) :=
    (dumbbellLpEquiv_vertexState m n c ⟨0, by omega⟩).symm
  rw [hsrc]
  have hconj := conj_pow_apply (dumbbellLpEquiv m n c)
    ((dumbbellSigned m n c).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num)) t
    (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩))
  change ((((dumbbellLpEquiv m n c).symm.trans
      (((dumbbellSigned m n c).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num)).trans
        (dumbbellLpEquiv m n c))).toLinearMap ^ t)
      (dumbbellLpEquiv m n c
        (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩)))).ofLp d = _
  rw [hconj]
  have hpow :=
    (dumbbellSigned m n c).szegedyWalkEquiv_pow_ofLp (1 / 2) (by norm_num) (by norm_num) t
      (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩))
  exact congrFun hpow ((dumbbellDartEquiv m n c).symm d)

/-- Router transfer fidelity under bridge sign `c` equals the signed-graph Szegedy state-transfer
fidelity on `dumbbellSigned m n c` at `α = 1 / 2`. -/
theorem dumbbellSwitchRouter_transferFidelity_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) (t : ℕ) :
    (dumbbellSwitchRouter hm hn).transferFidelity () c t =
      (dumbbellSigned m n c).stateFidelity (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ t := by
  rw [QuantumRouter.transferFidelity_def, QuantumRouter.evolvedSource_def,
    SignedSimpleGraph.stateFidelity_def]
  have hsrc : (dumbbellSwitchRouter hm hn).source =
      dumbbellLpEquiv m n c
        (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩)) :=
    (dumbbellLpEquiv_vertexState m n c ⟨0, by omega⟩).symm
  have hdst : (dumbbellSwitchRouter hm hn).dest () =
      dumbbellLpEquiv m n c
        (WithLp.toLp 2 ((dumbbellSigned m n c).vertexState ⟨2 * m + n, by omega⟩)) :=
    (dumbbellLpEquiv_vertexState m n c ⟨2 * m + n, by omega⟩).symm
  rw [hsrc, hdst]
  change ‖⟪dumbbellLpEquiv m n c _,
      (((dumbbellLpEquiv m n c).symm.trans
        (((dumbbellSigned m n c).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num)).trans
          (dumbbellLpEquiv m n c))).toLinearMap ^ t)
        (dumbbellLpEquiv m n c _)⟫_ℂ‖ ^ 2 = _
  rw [conj_pow_apply, (dumbbellLpEquiv m n c).inner_map_map]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  congr 1
  rw [(dumbbellSigned m n c).szegedyWalkEquiv_pow_ofLp (1 / 2) (by norm_num) (by norm_num) t]

/-- **Transmission mode** (`c = .neg`): `dumbbellSwitchRouter` deterministically forwards port `0`
to port `2m + n` at arrival time `t = m + 1 + n` with zero global phase `θ = 0`. -/
theorem dumbbellSwitchRouter_forwardsWithPhase_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellSwitchRouter hm hn).ForwardsWithPhase () .neg (m + 1 + n) 0 := by
  rw [QuantumRouter.forwardsWithPhase_iff]
  ext d
  rw [dumbbellSwitchRouter_evolvedSource_ofLp hm hn .neg (m + 1 + n) d,
    dumbbellNegBridge_szegedyWalk_pow_source hm hn]
  simp [dumbbellSwitchRouter, dumbbellLpEquiv, dumbbellDartEquiv]

/-- Unit transfer fidelity `F = 1` in transmission mode (`c = .neg`) at arrival time
`m + 1 + n`. -/
theorem dumbbellSwitchRouter_transferFidelity_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellSwitchRouter hm hn).transferFidelity () .neg (m + 1 + n) = 1 :=
  (dumbbellSwitchRouter_forwardsWithPhase_neg hm hn).transferFidelity_eq_one

/-- `dumbbellSwitchRouter` satisfies all three deterministic quantum routing axioms (choosing
transmission control `c = .neg` and arrival time `t = m + 1 + n`). -/
theorem dumbbellSwitchRouter_isDeterministic {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellSwitchRouter hm hn).IsDeterministic := by
  rw [QuantumRouter.isDeterministic_iff_forall_forwardsTo]
  exact fun _ ↦ ⟨.neg, m + 1 + n,
    QuantumRouter.forwardsTo_iff.mpr ⟨0, dumbbellSwitchRouter_forwardsWithPhase_neg hm hn⟩⟩

/-- Restriction of `dumbbellSwitchRouter` to fixed negative-bridge transmission control (`Unit`
control space). -/
def dumbbellTransmissionRouter {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    QuantumRouter (EuclideanSpace ℂ (dumbbellEvenGraph m n).Dart) Unit Unit where
  source := (dumbbellSwitchRouter hm hn).source
  norm_source := (dumbbellSwitchRouter hm hn).norm_source
  dest := (dumbbellSwitchRouter hm hn).dest
  orthonormal_dest := (dumbbellSwitchRouter hm hn).orthonormal_dest
  evol _ := (dumbbellSwitchRouter hm hn).evol .neg

/-- Projection characterization for `dumbbellTransmissionRouter`. -/
theorem dumbbellTransmissionRouter_def {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellTransmissionRouter hm hn).source = (dumbbellSwitchRouter hm hn).source ∧
      (dumbbellTransmissionRouter hm hn).dest = (dumbbellSwitchRouter hm hn).dest ∧
      (dumbbellTransmissionRouter hm hn).evol () = (dumbbellSwitchRouter hm hn).evol .neg :=
  ⟨rfl, rfl, rfl⟩

/-- The fixed-`.neg` transmission-mode router `dumbbellTransmissionRouter` satisfies all three
deterministic quantum routing axioms (`IsDeterministic`). -/
theorem dumbbellTransmissionRouter_isDeterministic {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellTransmissionRouter hm hn).IsDeterministic := by
  rw [QuantumRouter.isDeterministic_iff_forall_forwardsTo]
  intro k
  refine ⟨(), m + 1 + n, QuantumRouter.forwardsTo_iff.mpr ⟨0, ?_⟩⟩
  rw [Subsingleton.elim k (), QuantumRouter.forwardsWithPhase_iff,
    QuantumRouter.evolvedSource_def]
  have hf := dumbbellSwitchRouter_forwardsWithPhase_neg hm hn
  rw [QuantumRouter.forwardsWithPhase_iff, QuantumRouter.evolvedSource_def] at hf
  exact hf

/-- **Optical-delay / blocking mode** (`c = .pos`): for every discrete time `t : ℕ`,
`dumbbellSwitchRouter` never deterministically forwards port `0` to exit port `2m + n`. -/
theorem dumbbellSwitchRouter_not_forwardsTo_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (t : ℕ) :
    ¬ (dumbbellSwitchRouter hm hn).ForwardsTo () .pos t := by
  rw [QuantumRouter.forwardsTo_iff]
  rintro ⟨θ, hf⟩
  have hfid := hf.transferFidelity_eq_one
  rw [dumbbellSwitchRouter_transferFidelity_eq hm hn .pos t] at hfid
  have hd0 : (dumbbellAllPos m n).graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hdt : (dumbbellAllPos m n).graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hpst := ((dumbbellAllPos m n).hasPST_iff_stateFidelity_eq_one
    (by norm_num) (by norm_num) (by omega) (by omega) t).mpr hfid
  exact dumbbellAllPos_not_hasPST hm hn t hpst

/-- In optical-delay mode (`c = .pos`), the arrival-time transfer fidelity at `t = m + 1 + n` is
`64 / 81` (`< 1`). -/
theorem dumbbellSwitchRouter_transferFidelity_pos_arrival {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellSwitchRouter hm hn).transferFidelity () .pos (m + 1 + n) = 64 / 81 := by
  rw [dumbbellSwitchRouter_transferFidelity_eq hm hn .pos (m + 1 + n)]
  exact dumbbellAllPos_stateFidelity_arrival hm hn

end SwitchRouter

end Papers.arxiv_2609_39890
