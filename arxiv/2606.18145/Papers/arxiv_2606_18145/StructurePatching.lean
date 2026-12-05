module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.LineTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structure Theorem Step 1: Bottom-Up Patching

This file formalizes Step 1 of the proof of Theorem `thm:structure` (`main.tex:432`): iterating
`HasPatchingProperty` over marked segments from level `i₀` down to level `1`.

## Main definitions

* `totalPatchCost`, `totalRerouteCost`: per-shift patching and rerouting cost functionals.

## Main results

* `structure_patching_step`: produces an equivalent error `e₁` whose weight increase is bounded by
  `totalPatchCost`, whose non-end-portal weight on every segment interior is at most `τ`, and
  whose non-portal crossings on maximal segments of each line `ℓ` sum to at most `t(ℓ, e₀)`.
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 3. Step 1 (Patching, levels `i₀ → 1`) and Step 2 (Rerouting maximal segments, `1 → i₀`) -/

/-- Helper: `lineLevel a b ℓ` lies in `[1, i₀]`. -/
theorem lineLevel_mem_Icc {G : GridSpec} (a b : Fin (2 ^ G.i₀)) (ℓ : GridLine G) :
    1 ≤ lineLevel a b ℓ ∧ lineLevel a b ℓ ≤ G.i₀ :=
  ⟨one_le_lineLevel a b ℓ, lineLevel_le_i₀ a b ℓ⟩

/-- Exact patching cost associated with a coarse shift `(a, b)`:
`∑_{ℓ} ∑_{j = lineLevel a b ℓ}^{i₀} X_{ℓ, j}(s_perp) * (g * sideLen j)`. -/
@[expose] def totalPatchCost (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g β τ : ℕ) (a b : Fin (2 ^ P.i₀)) : ℕ :=
  let sh : Shift P.toGridSpec := ⟨a, b, c, d⟩
  ∑ ℓ : GridLine P.toGridSpec,
    ∑ j ∈ Finset.Icc (lineLevel a b ℓ) P.i₀,
      lineMarkedCount c d e₀ ℓ (perpCoarseShift sh ℓ) β τ j * (g * P.sideLen j)

/-- Sum expansion for `totalPatchCost`. -/
theorem totalPatchCost_eq_sum (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g β τ : ℕ) (a b : Fin (2 ^ P.i₀)) :
    totalPatchCost P c d e₀ g β τ a b =
      ∑ ℓ : GridLine P.toGridSpec,
        ∑ j ∈ Finset.Icc (lineLevel a b ℓ) P.i₀,
          lineMarkedCount c d e₀ ℓ (perpCoarseShift ⟨a, b, c, d⟩ ℓ) β τ j * (g * P.sideLen j) :=
  rfl

/-- Exact rerouting cost upper bound associated with a coarse shift `(a, b)`:
`∑_{ℓ} (g' * L / (2^{lineLevel a b ℓ} * m)) * t(ℓ, e₀)`. -/
@[expose] noncomputable def totalRerouteCost (P : PortalSpec) (c d : Fin P.s₀)
    (e₀ : PauliError P.L P.q) (g' : ℕ) (a b : Fin (2 ^ P.i₀)) : ℝ :=
  ∑ ℓ : GridLine P.toGridSpec,
    ((g' * P.L : ℝ) / ((2 ^ (lineLevel a b ℓ) : ℝ) * (P.portalBound : ℝ))) *
      (lineCrossings c d ℓ e₀ : ℝ)

/-- Sum expansion for `totalRerouteCost`. -/
theorem totalRerouteCost_eq_sum (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g' : ℕ) (a b : Fin (2 ^ P.i₀)) :
    totalRerouteCost P c d e₀ g' a b =
      ∑ ℓ : GridLine P.toGridSpec,
        ((g' * P.L : ℝ) / ((2 ^ (lineLevel a b ℓ) : ℝ) * (P.portalBound : ℝ))) *
          (lineCrossings c d ℓ e₀ : ℝ) := rfl

/-- `totalRerouteCost` is always nonnegative. -/
theorem totalRerouteCost_nonneg (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g' : ℕ) (a b : Fin (2 ^ P.i₀)) : 0 ≤ totalRerouteCost P c d e₀ g' a b :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Helper: replacing `restrictError A e` with `e'` (`errorSupport e' ⊆ B`). -/
theorem replace_error_props {L q p₀ : ℕ} [NeZero L] (C : Code2DTTI L q p₀)
    {e e' : PauliError L q} {A : Finset (Qubit L q)}
    (hsyn : C.syndrome e' = C.syndrome (restrictError A e)) :
    let eNew := e + restrictError A e + e'
    C.syndrome eNew = C.syndrome e ∧
    errorSupport eNew ⊆ (errorSupport e \ A) ∪ errorSupport e' ∧
    errorWeight eNew + (errorSupport e ∩ A).card ≤ errorWeight e + errorWeight e' ∧
    (∀ S : Finset (Qubit L q), Disjoint S A → Disjoint S (errorSupport e') →
      errorSupport eNew ∩ S = errorSupport e ∩ S) ∧
    (∀ S : Finset (Qubit L q), S ⊆ A →
      errorSupport eNew ∩ S = errorSupport e' ∩ S) := by
  intro eNew
  have hcompl : e + restrictError A e = restrictError Aᶜ e := by
    funext i
    simp only [Pi.add_apply]
    by_cases hi : i ∈ A
    · have hi' : i ∉ Aᶜ := by simp [hi]
      simp only [restrictError_apply_of_mem hi, restrictError_apply_of_notMem hi']
      ext <;> exact CharTwo.add_self_eq_zero _
    · have hi' : i ∈ Aᶜ := by simp [hi]
      simp [hi, hi']
  have hsdiff : errorSupport (e + restrictError A e) = errorSupport e \ A := by
    rw [hcompl, errorSupport_restrictError]
    ext i; simp [Finset.mem_sdiff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [eNew, C.syndrome_add, hsyn]
    funext g
    simp only [Pi.add_apply]
    calc C.syndrome e g + C.syndrome (restrictError A e) g + C.syndrome (restrictError A e) g
        = C.syndrome e g + (C.syndrome (restrictError A e) g +
            C.syndrome (restrictError A e) g) := by ring
      _ = C.syndrome e g := by rw [CharTwo.add_self_eq_zero, add_zero]
  · refine (errorSupport_add_subset _ _).trans ?_
    rw [hsdiff]
  · have hsplit := errorWeight_eq_restrict_add_compl A e
    have hwt1 : errorWeight (e + restrictError A e) = errorWeight (restrictError Aᶜ e) := by
      rw [hcompl]
    have hwtA : errorWeight (restrictError A e) = (errorSupport e ∩ A).card := by
      rw [← card_errorSupport, errorSupport_restrictError]
    have hle := errorWeight_add_le (e + restrictError A e) e'
    dsimp only [eNew]
    omega
  · intro S hSA hSe'
    ext i
    simp only [Finset.mem_inter, mem_errorSupport, eNew, hcompl, Pi.add_apply]
    constructor
    · rintro ⟨hne, hiS⟩
      have hiA : i ∉ A := Finset.disjoint_left.mp hSA hiS
      have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
      have hie' : e' i = 0 := by
        by_contra h0; exact Finset.disjoint_left.mp hSe' hiS ((mem_errorSupport).mpr h0)
      simp only [restrictError_apply_of_mem hiAc, hie', add_zero] at hne
      exact ⟨hne, hiS⟩
    · rintro ⟨hne, hiS⟩
      have hiA : i ∉ A := Finset.disjoint_left.mp hSA hiS
      have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
      have hie' : e' i = 0 := by
        by_contra h0; exact Finset.disjoint_left.mp hSe' hiS ((mem_errorSupport).mpr h0)
      simpa [restrictError_apply_of_mem hiAc, hie'] using ⟨hne, hiS⟩
  · intro S hSA
    ext i
    simp only [Finset.mem_inter, mem_errorSupport, eNew, hcompl, Pi.add_apply]
    constructor
    · rintro ⟨hne, hiS⟩
      have hiA : i ∈ A := hSA hiS
      have hiAc : i ∉ Aᶜ := by simp [hiA]
      simp only [restrictError_apply_of_notMem hiAc, zero_add] at hne
      exact ⟨hne, hiS⟩
    · rintro ⟨hne, hiS⟩
      have hiA : i ∈ A := hSA hiS
      have hiAc : i ∉ Aᶜ := by simp [hiA]
      simpa [restrictError_apply_of_notMem hiAc] using ⟨hne, hiS⟩

/-- Bijection between `{T : Segment G j | segGridLine sh T = ℓ}` and `Fin (2 ^ j)` whenever
`lineLevel sh.a sh.b ℓ ≤ j ≤ i₀`. -/
theorem segGridLine_filter_card {G : GridSpec} (sh : Shift G) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ G.i₀) (ℓ : GridLine G) :
    (∀ T : Segment G j, segGridLine sh T = ℓ → lineLevel sh.a sh.b ℓ ≤ j) ∧
    (∀ T₁ T₂ : Segment G j, segGridLine sh T₁ = ℓ → segGridLine sh T₂ = ℓ →
      T₁.segPos = T₂.segPos → T₁ = T₂) := by
  refine ⟨fun T hT ↦ hT ▸ lineLevel_segGridLine_le sh hj1 hj2 T, fun T₁ T₂ h1 h2 hsp ↦ ?_⟩
  have hsame := h1.trans h2.symm
  have ho : T₁.orient = T₂.orient := by
    have := congrArg GridLine.orient hsame
    simpa [segGridLine_orient] using this
  have hlp : T₁.linePos = T₂.linePos := by
    apply Fin.ext
    have hidx := congrArg (fun x : GridLine G ↦ x.idx.val) hsame
    have hpow : 2 ^ j * 2 ^ (G.i₀ - j) = 2 ^ G.i₀ := by
      rw [← pow_add, Nat.add_sub_of_le hj2]
    have hcancel : ∀ (s : ℕ),
        (s + T₁.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ =
        (s + T₂.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ → T₁.linePos.val = T₂.linePos.val := by
      intro s hm
      have hlt1 : T₁.linePos.val * 2 ^ (G.i₀ - j) < 2 ^ G.i₀ := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right T₁.linePos.isLt (Nat.two_pow_pos _)
      have hlt2 : T₂.linePos.val * 2 ^ (G.i₀ - j) < 2 ^ G.i₀ := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right T₂.linePos.isLt (Nat.two_pow_pos _)
      have hZ : ((T₁.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) =
          ((T₂.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) := by
        have hc : ((s + T₁.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) =
            ((s + T₂.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
        rw [Nat.cast_add, Nat.cast_add] at hc; exact add_left_cancel hc
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmod
    cases ho1 : T₁.orient
    · rw [segGridLine_of_horiz sh ho1, segGridLine_of_horiz sh (ho.symm.trans ho1)] at hidx
      exact hcancel sh.b.val hidx
    · rw [segGridLine_of_vert sh ho1, segGridLine_of_vert sh (ho.symm.trans ho1)] at hidx
      exact hcancel sh.a.val hidx
  exact Segment.ext ho hlp hsp

/-- **Step 1 of the Structure Theorem (`main.tex:432`)**: iterating `HasPatchingProperty` over
marked segments from level `i₀` down to level `1` produces an equivalent error `e₁` with:
1. `errorWeight e₁ ≤ errorWeight e₀ + totalPatchCost P sh.c sh.d e₀ g β τ sh.a sh.b`,
2. for every segment `T` of every level `1 ≤ i ≤ i₀`,
   `|(errorSupport e₁ ∩ siteQubits q (segInterior sh T \ segEndPortalSites sh T))| ≤ τ`,
3. for every grid line `ℓ` with `k = lineLevel sh.a sh.b ℓ`, summing non-portal interior weight
   over all maximal (level-`k`) segments `T` on `ℓ` is at most `lineCrossings sh.c sh.d ℓ e₀`. -/
theorem structure_patching_step (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {e₀ : PauliError P.L P.q} {g β τ : ℕ} (hβτ : β ≤ τ)
    (hpatch : HasPatchingProperty P C sh (C.syndrome e₀) g β) :
    ∃ e₁ : PauliError P.L P.q,
      C.syndrome e₁ = C.syndrome e₀ ∧
      errorWeight e₁ ≤ errorWeight e₀ + totalPatchCost P sh.c sh.d e₀ g β τ sh.a sh.b ∧
      (∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i),
        (errorSupport e₁ ∩
          siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)).card ≤ τ) ∧
      (∀ (ℓ : GridLine P.toGridSpec),
        let k := lineLevel sh.a sh.b ℓ
        (∑ T ∈ Finset.univ.filter (fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ),
          ((errorSupport e₁ ∩ siteQubits P.q (segInterior sh T)) \ P.segPortals sh T).card) ≤
          lineCrossings sh.c sh.d ℓ e₀) := by
  -- Induction on the number `m ∈ [0, i₀]` of completed levels (levels `i₀, i₀-1, ..., i₀+1-m`).
  -- After `m` levels, we have processed all levels `j` with `i₀ - m < j ≤ i₀`.
  have hlevel : ∀ m ≤ P.i₀,
      ∃ e : PauliError P.L P.q,
        C.syndrome e = C.syndrome e₀ ∧
        errorWeight e ≤ errorWeight e₀ +
          ∑ ℓ : GridLine P.toGridSpec,
            ∑ j ∈ (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter (fun j ↦ P.i₀ - m < j),
              lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ j * (g * P.sideLen j) ∧
        -- (A) Unprocessed lower-level segments (`1 ≤ j ≤ i₀ - m`) still match `e₀` on midpoints
        -- and satisfy the exact tree-residual invariant when `j = i₀ - m` (if `m > 0`).
        (∀ (j : ℕ), 1 ≤ j → j ≤ P.i₀ → ∀ (T : Segment P.toGridSpec j),
          (m = 0 → errorSupport e ∩ siteQubits P.q (segInterior sh T) =
            errorSupport e₀ ∩ siteQubits P.q (segInterior sh T)) ∧
          (j ≤ P.i₀ - m + 1 → ∀ (v : Site P.L), v ∈ segSites sh T → v ∉ segInterior sh T →
            ∀ b : Fin P.q, (v, b) ∈ errorSupport e ↔ (v, b) ∈ errorSupport e₀)) ∧
        -- (B) Every processed level `j` (`i₀ - m < j ≤ i₀`):
        --   (B1) on `j = i₀ - m + 1` (top processed level), full interior weight ≤ `resWt`,
        --   (B2) on every processed level `j > i₀ - m`, interior \ endPortals weight ≤ `τ`.
        (∀ (j : ℕ), P.i₀ - m < j → j ≤ P.i₀ → ∀ (T : Segment P.toGridSpec j),
          (j = P.i₀ - m + 1 →
            (errorSupport e ∩ siteQubits P.q (segInterior sh T)).card ≤
              (treeNode sh.c sh.d e₀ (segGridLine sh T)
                (perpCoarseShift sh (segGridLine sh T)) β τ (P.i₀ - j) T.segPos.val).2.2.1) ∧
          (errorSupport e ∩
            siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)).card ≤ τ) ∧
        -- (C) On every line `ℓ`, if `lineLevel ℓ ≤ i₀ - m`, total crossings on `ℓ` ≤ `t(ℓ, e₀)`;
        -- and if `lineLevel ℓ > i₀ - m`, non-end-portal crossings on maximal segments ≤ `t(ℓ, e₀)`.
        (∀ (ℓ : GridLine P.toGridSpec),
          let k := lineLevel sh.a sh.b ℓ
          (k ≤ P.i₀ - m → lineCrossings sh.c sh.d ℓ e ≤ lineCrossings sh.c sh.d ℓ e₀) ∧
          (P.i₀ - m < k →
            (∑ T ∈ Finset.univ.filter (fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ),
              ((errorSupport e ∩ siteQubits P.q (segInterior sh T)) \ P.segPortals sh T).card) ≤
              lineCrossings sh.c sh.d ℓ e₀)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨e₀, rfl, by simp, ?_, ?_, ?_⟩
      · intro j _ _ T; exact ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩
      · intro j hj1 hj2; omega
      · intro ℓ; dsimp only
        have hk2 := (lineLevel_mem_Icc sh.a sh.b ℓ).2
        exact ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨eCur, hsynCur, hwtCur, hA, hB, hC⟩ := ih (by omega)
      let jCur : ℕ := P.i₀ - m
      have hj1 : 1 ≤ jCur := by omega
      have hj2 : jCur ≤ P.i₀ := by omega
      -- Collect all marked level-`jCur` segments into a Finset `M`.
      let isMk : Segment P.toGridSpec jCur → Bool := fun T ↦
        (treeNode sh.c sh.d e₀ (segGridLine sh T)
          (perpCoarseShift sh (segGridLine sh T)) β τ m T.segPos.val).2.1
      let M : Finset (Segment P.toGridSpec jCur) :=
        Finset.univ.filter fun T ↦ isMk T = true
      -- Step through any subset `S ⊆ M` of marked level-`jCur` segments.
      have hinner : ∀ (S : Finset (Segment P.toGridSpec jCur)), S ⊆ M →
          ∃ e : PauliError P.L P.q,
            C.syndrome e = C.syndrome e₀ ∧
            errorWeight e ≤ errorWeight eCur + S.card * (g * P.sideLen jCur) ∧
            -- Outside `⋃_{T ∈ S} segBuffer sh T`, `e` equals `eCur`!
            (∀ q : Qubit P.L P.q,
              (∀ T ∈ S, q ∉ siteQubits P.q (segBuffer sh T)) →
              (q ∈ errorSupport e ↔ q ∈ errorSupport eCur)) ∧
            -- On every `T ∈ S`, `|e ∩ segInterior sh T| ≤ β`.
            (∀ T ∈ S, (errorSupport e ∩ siteQubits P.q (segInterior sh T)).card ≤ β) ∧
            -- On every level-`jCur` `T ∉ S`, `e` agrees with `eCur` on `T^\circ`.
            (∀ T : Segment P.toGridSpec jCur, T ∉ S →
              errorSupport e ∩ siteQubits P.q (segInterior sh T) =
                errorSupport eCur ∩ siteQubits P.q (segInterior sh T)) ∧
            -- For `lineLevel ℓ ≤ jCur`, `lineCrossings ℓ e ≤ lineCrossings ℓ eCur`.
            (∀ ℓ : GridLine P.toGridSpec, lineLevel sh.a sh.b ℓ ≤ jCur →
              lineCrossings sh.c sh.d ℓ e ≤ lineCrossings sh.c sh.d ℓ eCur) ∧
            -- For higher-level `T'` (`jCur < i ≤ i₀`), `|e ∩ (T'^\circ \ endPortals)| ≤ τ`.
            (∀ (i : ℕ), jCur < i → i ≤ P.i₀ → ∀ (T' : Segment P.toGridSpec i),
              (errorSupport e ∩
                siteQubits P.q (segInterior sh T' \ segEndPortalSites sh T')).card ≤ τ) := by
        intro S hSM
        classical
        induction S using Finset.induction_on with
        | empty =>
          refine ⟨eCur, hsynCur, by simp, fun _ _ ↦ Iff.rfl,
            fun _ h ↦ (Finset.notMem_empty _ h).elim,
            fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun i hi1 hi2 T' ↦ (hB i (by omega) hi2 T').2⟩
        | @insert T₀ S hT₀NotS ihS =>
          obtain ⟨eS, hsynS, hwtS, houtS, hpatS, hunS, hlineS, hhiS⟩ :=
            ihS (Finset.Subset.trans (Finset.subset_insert T₀ S) hSM)
          let A0 := siteQubits P.q (segInterior sh T₀)
          by_cases hgt : β < (errorSupport eS ∩ A0).card
          · obtain ⟨e', hbuf', hsyn', hwt', hcardT', _⟩ := hpatch jCur hj1 hj2 T₀ eS hsynS
            obtain ⟨hsynNew, hsuppNew, hwtNew, houtNew, hinNew⟩ :=
              replace_error_props C hsyn'
            let eNew := eS + restrictError A0 eS + e'
            have hA0_sub_buf : A0 ⊆ siteQubits P.q (segBuffer sh T₀) := fun ⟨v, b⟩ hv ↦
              (mem_siteQubits (q := P.q)).mpr
                (segInterior_subset_segBuffer sh T₀ ((mem_siteQubits (q := P.q)).mp hv))
            have he'_sub_buf : errorSupport e' ⊆ siteQubits P.q (segBuffer sh T₀) := hbuf'
            have hcard_onT0 : (errorSupport eNew ∩ A0).card ≤ β := by
              rw [hinNew A0 Finset.Subset.rfl]
              refine (Finset.card_le_card (Finset.inter_subset_inter_left ?_)).trans hcardT'
              intro ⟨v, b⟩ hv
              exact (mem_siteQubits (q := P.q)).mpr
                (segInterior_subset_segSites sh T₀ ((mem_siteQubits (q := P.q)).mp hv))
            refine ⟨eNew, hsynNew.trans hsynS, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hT₀NotS]
              have : errorWeight eNew ≤ errorWeight eS + g * P.sideLen jCur := by
                have hwtNew' := hwtNew
                dsimp only [eNew, A0] at hwtNew' ⊢; omega
              calc errorWeight eNew
                  ≤ errorWeight eS + g * P.sideLen jCur := this
                _ ≤ errorWeight eCur + S.card * (g * P.sideLen jCur) + g * P.sideLen jCur :=
                    Nat.add_le_add_right hwtS _
                _ = errorWeight eCur + (S.card + 1) * (g * P.sideLen jCur) := by ring
            · intro q hqOut
              have hqNotT0 : q ∉ siteQubits P.q (segBuffer sh T₀) :=
                hqOut T₀ (Finset.mem_insert_self _ _)
              have hdisjA : Disjoint {q} A0 :=
                Finset.disjoint_singleton_left.mpr fun h ↦ hqNotT0 (hA0_sub_buf h)
              have hdisjE : Disjoint {q} (errorSupport e') :=
                Finset.disjoint_singleton_left.mpr fun h ↦ hqNotT0 (he'_sub_buf h)
              have heq := houtNew {q} hdisjA hdisjE
              have hiff1 : q ∈ errorSupport eNew ↔ q ∈ errorSupport eS := by
                have h := Finset.ext_iff.mp heq q
                dsimp only [eNew]
                simpa [Finset.mem_inter, Finset.mem_singleton] using h
              exact hiff1.trans (houtS q fun T hT ↦ hqOut T (Finset.mem_insert_of_mem hT))
            · intro T hT
              rw [Finset.mem_insert] at hT
              rcases hT with rfl | hTS
              · exact hcard_onT0
              · have hne : T₀ ≠ T := fun h ↦ hT₀NotS (h ▸ hTS)
                have hdisjB := segBuffer_disjoint_segInterior_sameLevel sh hj1 hj2 hne
                have hdisjQ : Disjoint (siteQubits P.q (segInterior sh T))
                    (siteQubits P.q (segBuffer sh T₀)) := by
                  rw [Finset.disjoint_left]
                  intro ⟨v, b⟩ h1 h2
                  exact Finset.disjoint_left.mp hdisjB
                    ((mem_siteQubits (q := P.q)).mp h2) ((mem_siteQubits (q := P.q)).mp h1)
                rw [houtNew _ (hdisjQ.mono_right hA0_sub_buf) (hdisjQ.mono_right he'_sub_buf)]
                exact hpatS T hTS
            · intro T hTNot
              have hne : T₀ ≠ T := fun h ↦ hTNot (h ▸ Finset.mem_insert_self _ _)
              have hTNotS : T ∉ S := fun h ↦ hTNot (Finset.mem_insert_of_mem h)
              have hdisjB := segBuffer_disjoint_segInterior_sameLevel sh hj1 hj2 hne
              have hdisjQ : Disjoint (siteQubits P.q (segInterior sh T))
                  (siteQubits P.q (segBuffer sh T₀)) := by
                rw [Finset.disjoint_left]
                intro ⟨v, b⟩ h1 h2
                exact Finset.disjoint_left.mp hdisjB
                  ((mem_siteQubits (q := P.q)).mp h2) ((mem_siteQubits (q := P.q)).mp h1)
              rw [houtNew _ (hdisjQ.mono_right hA0_sub_buf) (hdisjQ.mono_right he'_sub_buf)]
              exact hunS T hTNotS
            · intro ℓ hℓ
              refine le_trans ?_ (hlineS ℓ hℓ)
              simp only [lineCrossings_eq_card]
              let Lq := siteQubits P.q (lineSites sh.c sh.d ℓ)
              by_cases hsame : segGridLine sh T₀ = ℓ
              · have hA0_sub_L : A0 ⊆ Lq := by
                  intro ⟨v, b⟩ hv
                  exact (mem_siteQubits (q := P.q)).mpr (hsame ▸
                    segSites_subset_lineSites sh hj2 T₀
                      (segInterior_subset_segSites sh T₀ ((mem_siteQubits (q := P.q)).mp hv)))
                have he'_inter_L : errorSupport e' ∩ Lq ⊆ A0 := by
                  intro ⟨v, b⟩ hv
                  rw [Finset.mem_inter] at hv
                  have hvBuf := (mem_siteQubits (q := P.q)).mp (hbuf' hv.1)
                  have hvLine := (mem_siteQubits (q := P.q)).mp hv.2
                  by_cases hvT0 : v ∈ segSites sh T₀
                  · rw [mem_siteQubits, ← segBuffer_inter_segSites sh hj1 hj2 T₀]
                    exact Finset.mem_inter.mpr ⟨hvBuf, hvT0⟩
                  · exfalso
                    obtain ⟨t', d', ht'1, ht'2, hd1, hd2, hpt⟩ := (mem_segBuffer sh T₀).mp hvBuf
                    have hd0 : d' ≠ 0 := fun h0 ↦ hvT0 (by
                      subst h0; exact (mem_segSites sh T₀).mpr ⟨t', by omega, hpt⟩)
                    have hdx : d' = -2 ∨ d' = -1 ∨ d' = 1 ∨ d' = 2 := by omega
                    have hL_eq : (segGridLine sh T₀).orient = ℓ.orient := by rw [hsame]
                    rw [mem_lineSites] at hvLine
                    have hvT0_line : segPoint sh T₀ t' ∈ lineSites sh.c sh.d ℓ :=
                      hsame ▸ segSites_subset_lineSites sh hj2 T₀
                        ((mem_segSites sh T₀).mpr ⟨t', by omega, rfl⟩)
                    rw [mem_lineSites] at hvT0_line
                    have hdiff : (d' : ZMod P.L) = 0 := by
                      cases ho : T₀.orient
                      · have h1 := congrArg Prod.snd hpt
                        rw [segOffsetPoint_of_horiz sh ho] at h1
                        have hℓo : ℓ.orient = .horiz := by
                          rw [← hsame, segGridLine_orient, ho]
                        have h2 : (segPoint sh T₀ t').2 = lineCoord sh.c sh.d ℓ := by
                          simpa [hℓo] using hvT0_line
                        rw [segPoint_of_horiz sh ho] at h2
                        dsimp only at h1 h2
                        have h3 : v.2 = lineCoord sh.c sh.d ℓ := by
                          simpa [hℓo] using hvLine
                        rw [h3, ← h2] at h1
                        linear_combination h1
                      · have h1 := congrArg Prod.fst hpt
                        rw [segOffsetPoint_of_vert sh ho] at h1
                        have hℓo : ℓ.orient = .vert := by
                          rw [← hsame, segGridLine_orient, ho]
                        have h2 : (segPoint sh T₀ t').1 = lineCoord sh.c sh.d ℓ := by
                          simpa [hℓo] using hvT0_line
                        rw [segPoint_of_vert sh ho] at h2
                        dsimp only at h1 h2
                        have h3 : v.1 = lineCoord sh.c sh.d ℓ := by
                          simpa [hℓo] using hvLine
                        rw [h3, ← h2] at h1
                        linear_combination h1
                    exact P.small_offset_ne_sub_mul P.hs₀ P.s₀_dvd_L hdx (a₁ := 0) (a₂ := 0)
                      (by simpa using hdiff)
                have hpart_new : errorSupport eNew ∩ Lq ⊆
                    ((errorSupport eS ∩ Lq) \ A0) ∪ (errorSupport eNew ∩ A0) := by
                  intro q hq
                  rw [Finset.mem_inter] at hq
                  by_cases hqA : q ∈ A0
                  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq.1, hqA⟩)
                  · refine Finset.mem_union_left _ ?_
                    rw [Finset.mem_sdiff, Finset.mem_inter]
                    have hqSup := hsuppNew hq.1
                    rw [Finset.mem_union] at hqSup
                    rcases hqSup with h1 | h2
                    · exact ⟨⟨(Finset.mem_sdiff.mp h1).1, hq.2⟩, hqA⟩
                    · exact (hqA (he'_inter_L (Finset.mem_inter.mpr ⟨h2, hq.2⟩))).elim
                have hpart_old : ((errorSupport eS ∩ Lq) \ A0).card + (errorSupport eS ∩ A0).card =
                    (errorSupport eS ∩ Lq).card := by
                  have hsubA : errorSupport eS ∩ A0 ⊆ errorSupport eS ∩ Lq :=
                    Finset.inter_subset_inter_left hA0_sub_L
                  have hsdiff_eq : (errorSupport eS ∩ Lq) \ (errorSupport eS ∩ A0) =
                      (errorSupport eS ∩ Lq) \ A0 := by ext x; simp; tauto
                  rw [← hsdiff_eq, Finset.card_sdiff_add_card_eq_card hsubA]
                calc (errorSupport eNew ∩ Lq).card
                    ≤ (((errorSupport eS ∩ Lq) \ A0) ∪ (errorSupport eNew ∩ A0)).card :=
                      Finset.card_le_card hpart_new
                  _ ≤ ((errorSupport eS ∩ Lq) \ A0).card + (errorSupport eNew ∩ A0).card :=
                      Finset.card_union_le _ _
                  _ ≤ ((errorSupport eS ∩ Lq) \ A0).card + β :=
                      Nat.add_le_add_left hcard_onT0 _
                  _ ≤ ((errorSupport eS ∩ Lq) \ A0).card + (errorSupport eS ∩ A0).card := by omega
                  _ = (errorSupport eS ∩ Lq).card := hpart_old
              · -- `segGridLine sh T₀ ≠ ℓ` and `lineLevel ℓ ≤ jCur`: `segBuffer sh T₀` is DISJOINT
                -- from `lineSites sh.c sh.d ℓ`!
                have hdisjL : Disjoint Lq (siteQubits P.q (segBuffer sh T₀)) := by
                  rw [Finset.disjoint_left]
                  intro ⟨v, b⟩ hvL hvBuf
                  have hvL' := (mem_siteQubits (q := P.q)).mp hvL
                  have hvBuf' := (mem_siteQubits (q := P.q)).mp hvBuf
                  -- Every vertex on `ℓ` lies in `segSites sh T'` for some level-`k` segment `T'`
                  -- on `ℓ` (where `k = lineLevel ℓ ≤ jCur`).
                  let k := lineLevel sh.a sh.b ℓ
                  have hk1 : 1 ≤ k := (lineLevel_mem_Icc sh.a sh.b ℓ).1
                  have hkj : k ≤ jCur := hℓ
                  have hk2 : k ≤ P.i₀ := le_trans hkj hj2
                  have hdiv := (lineLevel_le_iff sh.a sh.b ℓ hk1 hk2).mp le_rfl
                  obtain ⟨lp, hlp_eq⟩ := hdiv
                  have hlp_lt : lp < 2 ^ k := by
                    have hoff_lt : lineOffset ℓ.idx
                        (match ℓ.orient with | .vert => sh.a | .horiz => sh.b) < 2 ^ P.i₀ :=
                      Nat.mod_lt _ (Nat.two_pow_pos P.i₀)
                    have hpow : 2 ^ k * 2 ^ (P.i₀ - k) = 2 ^ P.i₀ := by
                      rw [← pow_add, Nat.add_sub_of_le hk2]
                    have hlp_eq' : lineOffset ℓ.idx
                        (match ℓ.orient with | .vert => sh.a | .horiz => sh.b) =
                        2 ^ (P.i₀ - k) * lp := hlp_eq
                    rw [hlp_eq', ← hpow, mul_comm (2 ^ k)] at hoff_lt
                    exact Nat.lt_of_mul_lt_mul_left hoff_lt
                  -- Construct `T' : Segment k` on `ℓ` containing `v`.
                  have hv_on_seg : ∃ T' : Segment P.toGridSpec k,
                      segGridLine sh T' = ℓ ∧ v ∈ segSites sh T' := by
                    have hpos_of_coord : ∀ (orig : ℕ) (z : ZMod P.L),
                        ∃ (sp : Fin (2 ^ k)) (t : ℕ), t ≤ P.sideLen k ∧
                          ((orig + sp.val * P.sideLen k + t : ℕ) : ZMod P.L) = z := by
                      intro orig z
                      let diff := (z - (orig : ZMod P.L)).val
                      have hdiff_lt : diff < P.L := ZMod.val_lt _
                      have hspos := P.sideLen_pos k
                      have hmulL := P.two_pow_mul_sideLen hk2
                      have hq_lt : diff / P.sideLen k < 2 ^ k := by
                        rw [Nat.div_lt_iff_lt_mul hspos, hmulL]; exact hdiff_lt
                      refine ⟨⟨diff / P.sideLen k, hq_lt⟩, diff % P.sideLen k,
                        le_of_lt (Nat.mod_lt _ hspos), ?_⟩
                      have hdivmod :
                          diff / P.sideLen k * P.sideLen k + diff % P.sideLen k = diff := by
                        rw [mul_comm]; exact Nat.div_add_mod diff (P.sideLen k)
                      rw [Nat.add_assoc, hdivmod]
                      simp only [diff, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
                    have hgl : ∀ (sp : Fin (2 ^ k)),
                        segGridLine sh ⟨ℓ.orient, ⟨lp, hlp_lt⟩, sp⟩ = ℓ := by
                      intro sp
                      have hmod_back : ∀ (u s : Fin (2 ^ P.i₀)),
                          lineOffset u s = 2 ^ (P.i₀ - k) * lp →
                          (s.val + lp * 2 ^ (P.i₀ - k)) % 2 ^ P.i₀ = u.val := by
                        intro u s hEq
                        have hmul_eq : lp * 2 ^ (P.i₀ - k) = lineOffset u s := by
                          rw [mul_comm]; exact hEq.symm
                        rw [hmul_eq, lineOffset_eq_mod]
                        have hu := u.isLt; have hs := s.isLt
                        by_cases hsu : s.val ≤ u.val
                        · have h1 : (u.val + 2 ^ P.i₀ - s.val) % 2 ^ P.i₀ = u.val - s.val := by
                            have : u.val + 2 ^ P.i₀ - s.val = (u.val - s.val) + 2 ^ P.i₀ := by omega
                            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                          rw [h1, Nat.add_sub_of_le hsu, Nat.mod_eq_of_lt hu]
                        · have h1 : (u.val + 2 ^ P.i₀ - s.val) % 2 ^ P.i₀ =
                              u.val + 2 ^ P.i₀ - s.val := Nat.mod_eq_of_lt (by omega)
                          rw [h1]
                          have : s.val + (u.val + 2 ^ P.i₀ - s.val) = u.val + 2 ^ P.i₀ := by omega
                          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
                      rcases ℓ with ⟨o, u⟩
                      cases o
                      · rw [segGridLine_horiz]
                        congr 1; apply Fin.ext; exact hmod_back u sh.b hlp_eq
                      · rw [segGridLine_vert]
                        congr 1; apply Fin.ext; exact hmod_back u sh.a hlp_eq
                    cases ho : ℓ.orient
                    · obtain ⟨sp, t, ht, hx⟩ := hpos_of_coord sh.xOriginNat v.1
                      let T' : Segment P.toGridSpec k := ⟨ℓ.orient, ⟨lp, hlp_lt⟩, sp⟩
                      refine ⟨T', hgl sp, (mem_segSites sh T').mpr ⟨t, ht, ?_⟩⟩
                      have hy_on := segSites_subset_lineSites sh hk2 T'
                        ((mem_segSites sh T').mpr ⟨t, ht, rfl⟩)
                      rw [hgl sp, mem_lineSites] at hy_on
                      rw [mem_lineSites] at hvL'
                      refine Prod.ext ?_ ?_
                      · rw [segPoint_of_horiz sh (show T'.orient = .horiz from ho)]
                        simpa [T', Shift.xOriginNat_eq] using hx
                      · simp only [ho] at hy_on hvL'
                        exact hy_on.trans hvL'.symm
                    · obtain ⟨sp, t, ht, hy⟩ := hpos_of_coord sh.yOriginNat v.2
                      let T' : Segment P.toGridSpec k := ⟨ℓ.orient, ⟨lp, hlp_lt⟩, sp⟩
                      refine ⟨T', hgl sp, (mem_segSites sh T').mpr ⟨t, ht, ?_⟩⟩
                      have hx_on := segSites_subset_lineSites sh hk2 T'
                        ((mem_segSites sh T').mpr ⟨t, ht, rfl⟩)
                      rw [hgl sp, mem_lineSites] at hx_on
                      rw [mem_lineSites] at hvL'
                      refine Prod.ext ?_ ?_
                      · simp only [ho] at hx_on hvL'
                        exact hx_on.trans hvL'.symm
                      · rw [segPoint_of_vert sh (show T'.orient = .vert from ho)]
                        simpa [T', Shift.yOriginNat_eq] using hy
                  obtain ⟨T', hT'_line, hvT'⟩ := hv_on_seg
                  exact Finset.disjoint_left.mp
                    (segBuffer_disjoint_lowerLevel_ne_line sh hk1 hkj hj2 T' T₀
                      (hT'_line.symm ▸ hsame)) hvBuf' hvT'
                rw [houtNew Lq (hdisjL.mono_right hA0_sub_buf) (hdisjL.mono_right he'_sub_buf)]
            · intro i hi1 hi2 T'
              let Q' := siteQubits P.q (segInterior sh T' \ segEndPortalSites sh T')
              by_cases hsub : segInterior sh T' ⊆ segInterior sh T₀
              · have hQ'_sub : Q' ⊆ A0 := by
                  intro ⟨v, b⟩ hv
                  exact (mem_siteQubits (q := P.q)).mpr
                    (hsub (Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)).1)
                rw [hinNew Q' hQ'_sub]
                calc (errorSupport e' ∩ Q').card
                    ≤ (errorSupport e' ∩ siteQubits P.q (segSites sh T₀)).card :=
                      Finset.card_le_card (Finset.inter_subset_inter_left
                        (hQ'_sub.trans fun ⟨v, b⟩ hv ↦
                        (mem_siteQubits (q := P.q)).mpr
                          (segInterior_subset_segSites sh T₀ ((mem_siteQubits (q := P.q)).mp hv))))
                  _ ≤ β := hcardT'
                  _ ≤ τ := hβτ
              · have hdisjQ' : Disjoint Q' (siteQubits P.q (segBuffer sh T₀)) := by
                  rw [Finset.disjoint_left]
                  intro ⟨v, b⟩ hvQ hvBuf
                  have hvS := Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hvQ)
                  have hvB := (mem_siteQubits (q := P.q)).mp hvBuf
                  by_cases hline : segGridLine sh T₀ = segGridLine sh T'
                  · -- Same line, higher-level `T'` not in `T₀`: disjoint from `segBuffer`.
                    have hho : T₀.orient = T'.orient := by
                      have := congrArg GridLine.orient hline; simpa [segGridLine_orient] using this
                    have hvInt0 : v ∈ segInterior sh T₀ := by
                      by_cases hvT0 : v ∈ segSites sh T₀
                      · rw [← segBuffer_inter_segSites sh hj1 hj2 T₀]
                        exact Finset.mem_inter.mpr ⟨hvB, hvT0⟩
                      · exfalso
                        -- Off `T₀` on the same line is impossible since `d ∈ {-2,-1,1,2}`!
                        obtain ⟨t0, d0, ht0a, ht0b, hd1, hd2, hpt⟩ := (mem_segBuffer sh T₀).mp hvB
                        have hdne0 : d0 ≠ 0 := fun h0 ↦ hvT0 (by
                          subst h0; exact (mem_segSites sh T₀).mpr ⟨t0, by omega, hpt⟩)
                        have hdx : d0 = -2 ∨ d0 = -1 ∨ d0 = 1 ∨ d0 = 2 := by omega
                        have hvL1 := segSites_subset_lineSites sh hi2 T'
                          (segInterior_subset_segSites sh T' hvS.1)
                        have hvL2 := segSites_subset_lineSites sh hj2 T₀
                          ((mem_segSites sh T₀).mpr ⟨t0, by omega, rfl⟩)
                        rw [← hline] at hvL1
                        rw [mem_lineSites] at hvL1 hvL2
                        have hdiff : (d0 : ZMod P.L) = 0 := by
                          cases ho : T₀.orient
                          · have h1 := congrArg Prod.snd hpt
                            rw [segOffsetPoint_of_horiz sh ho] at h1
                            rw [segGridLine_orient, ho] at hvL1 hvL2
                            rw [segPoint_of_horiz sh ho] at hvL2
                            dsimp only at h1 hvL2
                            rw [hvL1, hvL2] at h1; linear_combination h1
                          · have h1 := congrArg Prod.fst hpt
                            rw [segOffsetPoint_of_vert sh ho] at h1
                            rw [segGridLine_orient, ho] at hvL1 hvL2
                            rw [segPoint_of_vert sh ho] at hvL2
                            dsimp only at h1 hvL2
                            rw [hvL1, hvL2] at h1; linear_combination h1
                        exact P.small_offset_ne_sub_mul P.hs₀ P.s₀_dvd_L hdx (a₁ := 0) (a₂ := 0)
                          (by simpa using hdiff)
                    -- Now `v ∈ segInterior sh T₀ ∩ segInterior sh T'` on the same line implies
                    -- `segInterior sh T' ⊆ segInterior sh T₀`, contradicting `hsub`!
                    apply hsub
                    obtain ⟨t₀, ht0a, ht0b, heq0⟩ := (mem_segInterior sh T₀).mp hvInt0
                    obtain ⟨t', ht'a, ht'b, heq'⟩ := (mem_segInterior sh T').mp hvS.1
                    obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen (Nat.le_of_lt hi1) hi2
                    have hmulL := P.two_pow_mul_sideLen hj2
                    have hmulL' := P.two_pow_mul_sideLen hi2
                    have hblock : ∀ (orig : ℕ),
                        (((orig + T₀.segPos.val * P.sideLen jCur + t₀ : ℕ) : ZMod P.L) =
                          ((orig + T'.segPos.val * P.sideLen i + t' : ℕ) : ZMod P.L)) →
                        T'.segPos.val / r = T₀.segPos.val := by
                      intro orig heq
                      have hsubZ : ((T₀.segPos.val * P.sideLen jCur + t₀ : ℕ) : ZMod P.L) =
                          ((T'.segPos.val * P.sideLen i + t' : ℕ) : ZMod P.L) := by
                        push_cast at heq ⊢; linear_combination heq
                      have hlt1 : T₀.segPos.val * P.sideLen jCur + t₀ < P.L := by
                        rw [← hmulL]
                        have h1 : (T₀.segPos.val + 1) * P.sideLen jCur ≤
                            2 ^ jCur * P.sideLen jCur :=
                          Nat.mul_le_mul_right _ T₀.segPos.isLt
                        have h2 : (T₀.segPos.val + 1) * P.sideLen jCur =
                            T₀.segPos.val * P.sideLen jCur + P.sideLen jCur := by ring
                        omega
                      have hlt2 : T'.segPos.val * P.sideLen i + t' < P.L := by
                        rw [← hmulL']
                        have h1 : (T'.segPos.val + 1) * P.sideLen i ≤ 2 ^ i * P.sideLen i :=
                          Nat.mul_le_mul_right _ T'.segPos.isLt
                        have h2 : (T'.segPos.val + 1) * P.sideLen i =
                            T'.segPos.val * P.sideLen i + P.sideLen i := by ring
                        omega
                      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsubZ
                      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
                      have hdiv := congrArg (· / P.sideLen jCur) hmod
                      have hsj := P.sideLen_pos jCur
                      rw [mul_comm T₀.segPos.val, Nat.mul_add_div hsj, Nat.div_eq_of_lt ht0b,
                        add_zero] at hdiv
                      have hsi := P.sideLen_pos i
                      have hdiv2 : (T'.segPos.val * P.sideLen i + t') / P.sideLen jCur =
                          T'.segPos.val / r := by
                        rw [hr, ← Nat.div_div_eq_div_mul, mul_comm T'.segPos.val,
                          Nat.mul_add_div hsi, Nat.div_eq_of_lt ht'b, add_zero]
                      rw [hdiv2] at hdiv
                      exact hdiv.symm
                    have hdiv_eq : T'.segPos.val / r = T₀.segPos.val := by
                      cases ho : T₀.orient
                      · have hx := congrArg Prod.fst (heq0.trans heq'.symm)
                        rw [segPoint_of_horiz sh ho, segPoint_of_horiz sh (hho.symm.trans ho)] at hx
                        exact hblock sh.xOriginNat hx
                      · have hy := congrArg Prod.snd (heq0.trans heq'.symm)
                        rw [segPoint_of_vert sh ho, segPoint_of_vert sh (hho.symm.trans ho)] at hy
                        exact hblock sh.yOriginNat hy
                    intro w hw
                    obtain ⟨tw, htw1, htw2, rfl⟩ := (mem_segInterior sh T').mp hw
                    have hr_pos : 0 < r := by
                      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
                      rw [h0, mul_zero] at hr; have := P.sideLen_pos jCur; omega
                    have hrem_lt : T'.segPos.val % r < r := Nat.mod_lt _ hr_pos
                    have htw_lt : (T'.segPos.val % r) * P.sideLen i + tw < P.sideLen jCur := by
                      rw [hr]
                      have h1 : (T'.segPos.val % r + 1) * P.sideLen i ≤ r * P.sideLen i :=
                        Nat.mul_le_mul_right _ hrem_lt
                      have h2 : (T'.segPos.val % r + 1) * P.sideLen i =
                          (T'.segPos.val % r) * P.sideLen i + P.sideLen i := by ring
                      have h3 : r * P.sideLen i = P.sideLen i * r := mul_comm _ _
                      omega
                    refine (mem_segInterior sh T₀).mpr
                      ⟨(T'.segPos.val % r) * P.sideLen i + tw, by omega, htw_lt, ?_⟩
                    have hnat_eq : T₀.segPos.val * P.sideLen jCur +
                        ((T'.segPos.val % r) * P.sideLen i + tw) =
                        T'.segPos.val * P.sideLen i + tw := by
                      rw [← hdiv_eq, hr]
                      have hdm := Nat.div_add_mod T'.segPos.val r
                      calc (T'.segPos.val / r) * (P.sideLen i * r) +
                            ((T'.segPos.val % r) * P.sideLen i + tw)
                          = (r * (T'.segPos.val / r) + T'.segPos.val % r) * P.sideLen i + tw := by
                            ring
                        _ = T'.segPos.val * P.sideLen i + tw := by rw [hdm]
                    have hcoord_eq :
                        segPoint sh T₀ ((T'.segPos.val % r) * P.sideLen i + tw) =
                          segPoint sh T' tw := by
                      have hline_coord :
                          lineCoord sh.c sh.d (segGridLine sh T₀) =
                            lineCoord sh.c sh.d (segGridLine sh T') := by rw [hline]
                      have hmem0 := segSites_subset_lineSites sh hj2 T₀
                        ((mem_segSites sh T₀).mpr ⟨0, Nat.zero_le _, rfl⟩)
                      have hmem' := segSites_subset_lineSites sh hi2 T'
                        ((mem_segSites sh T').mpr ⟨0, Nat.zero_le _, rfl⟩)
                      rw [mem_lineSites] at hmem0 hmem'
                      cases ho : T₀.orient
                      · rw [segPoint_of_horiz sh ho, segPoint_of_horiz sh (hho.symm.trans ho)]
                        refine Prod.ext ?_ ?_
                        · dsimp only; congr 1; rw [Nat.add_assoc, Nat.add_assoc, hnat_eq]
                        · rw [segGridLine_orient, ho] at hmem0
                          rw [segGridLine_orient, hho.symm.trans ho] at hmem'
                          rw [segPoint_of_horiz sh ho] at hmem0
                          rw [segPoint_of_horiz sh (hho.symm.trans ho)] at hmem'
                          exact hmem0.trans (hline_coord.trans hmem'.symm)
                      · rw [segPoint_of_vert sh ho, segPoint_of_vert sh (hho.symm.trans ho)]
                        refine Prod.ext ?_ ?_
                        · rw [segGridLine_orient, ho] at hmem0
                          rw [segGridLine_orient, hho.symm.trans ho] at hmem'
                          rw [segPoint_of_vert sh ho] at hmem0
                          rw [segPoint_of_vert sh (hho.symm.trans ho)] at hmem'
                          exact hmem0.trans (hline_coord.trans hmem'.symm)
                        · dsimp only; congr 1; rw [Nat.add_assoc, Nat.add_assoc, hnat_eq]
                    exact hcoord_eq
                  · exact hvS.2 (lowerLevel_buffer_inter_segInterior_subset sh hj1 hi1 hi2 T' T₀
                      hline (Finset.mem_inter.mpr ⟨hvB, hvS.1⟩))
                rw [houtNew Q' (hdisjQ'.mono_right hA0_sub_buf) (hdisjQ'.mono_right he'_sub_buf)]
                exact hhiS i hi1 hi2 T'
          · -- Already `|eS ∩ A0| ≤ β`: do nothing (0 cost)!
            push Not at hgt
            refine ⟨eS, hsynS, ?_, ?_, ?_, ?_, hlineS, hhiS⟩
            · rw [Finset.card_insert_of_notMem hT₀NotS]
              calc errorWeight eS
                  ≤ errorWeight eCur + S.card * (g * P.sideLen jCur) := hwtS
                _ ≤ errorWeight eCur + (S.card + 1) * (g * P.sideLen jCur) := by
                    have : S.card * (g * P.sideLen jCur) ≤ (S.card + 1) * (g * P.sideLen jCur) :=
                      Nat.mul_le_mul_right _ (Nat.le_succ _)
                    omega
            · intro q hqOut
              exact houtS q fun T hT ↦ hqOut T (Finset.mem_insert_of_mem hT)
            · intro T hT
              rw [Finset.mem_insert] at hT
              rcases hT with rfl | hTS
              · exact hgt
              · exact hpatS T hTS
            · intro T hTNot
              exact hunS T fun h ↦ hTNot (Finset.mem_insert_of_mem h)
      obtain ⟨eNext, hsynNext, hwtNext, houtNext, hpatNext, hunNext, hlineNext, hhiNext⟩ :=
        hinner M Finset.Subset.rfl
      -- Bound `M.card` by `∑ ℓ (if lineLevel ℓ ≤ jCur then lineMarkedCount ... else 0)`.
      have hM_card : M.card * (g * P.sideLen jCur) ≤
          ∑ ℓ : GridLine P.toGridSpec,
            if lineLevel sh.a sh.b ℓ ≤ jCur then
              lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ jCur * (g * P.sideLen jCur)
            else 0 := by
        have hpull : ∀ ℓ : GridLine P.toGridSpec,
            (if lineLevel sh.a sh.b ℓ ≤ jCur then
              lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ jCur * (g * P.sideLen jCur)
            else 0) =
            (if lineLevel sh.a sh.b ℓ ≤ jCur then
              lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ jCur else 0) *
              (g * P.sideLen jCur) := fun ℓ ↦ by split_ifs <;> simp
        simp_rw [hpull]
        rw [← Finset.sum_mul]
        refine Nat.mul_le_mul_right _ ?_
        have hpartM : M.card = ∑ ℓ : GridLine P.toGridSpec,
            (M.filter fun T ↦ segGridLine sh T = ℓ).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext T; simp
          · intro ℓ₁ _ ℓ₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro T h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpartM]
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · rw [lineMarkedCount_eq_card]
          refine Finset.card_le_card_of_injOn (fun T ↦ T.segPos.val) (fun T hT ↦ ?_)
            (fun T₁ h1 T₂ h2 heq ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter] at hT
            have hTmk := (Finset.mem_filter.mp hT.1).2
            rw [Finset.mem_coe]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr T.segPos.isLt, ?_⟩
            have hsubm : P.i₀ - jCur = m := by omega
            simpa [isMk, hT.2, hsubm] using hTmk
          · rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            exact (segGridLine_filter_card sh hj1 hj2 ℓ).2 T₁ T₂ h1.2 h2.2 (Fin.ext heq)
        · have hempty : M.filter (fun T ↦ segGridLine sh T = ℓ) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro T hT
            exact hℓ ((segGridLine_filter_card sh hj1 hj2 ℓ).1 T (Finset.mem_filter.mp hT).2)
          rw [hempty, Finset.card_empty]
      -- Verify all invariants for `m + 1`!
      refine ⟨eNext, hsynNext, ?_, ?_, ?_, ?_⟩
      · calc errorWeight eNext
            ≤ errorWeight eCur + M.card * (g * P.sideLen jCur) := hwtNext
          _ ≤ errorWeight e₀ +
                (∑ ℓ : GridLine P.toGridSpec,
                  ∑ j ∈ (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter (fun j ↦ P.i₀ - m < j),
                    lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ j *
                      (g * P.sideLen j)) +
                (∑ ℓ : GridLine P.toGridSpec,
                  if lineLevel sh.a sh.b ℓ ≤ jCur then
                    lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ jCur *
                      (g * P.sideLen jCur)
                  else 0) := Nat.add_le_add hwtCur hM_card
          _ = errorWeight e₀ +
                ∑ ℓ : GridLine P.toGridSpec,
                  ∑ j ∈ (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter
                      (fun j ↦ P.i₀ - (m + 1) < j),
                    lineMarkedCount sh.c sh.d e₀ ℓ (perpCoarseShift sh ℓ) β τ j *
                      (g * P.sideLen j) := by
              rw [add_assoc, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              by_cases hℓ : lineLevel sh.a sh.b ℓ ≤ jCur
              · have hins : (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter
                      (fun j ↦ P.i₀ - (m + 1) < j) =
                    insert jCur ((Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter
                      (fun j ↦ P.i₀ - m < j)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : jCur ∉ (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter
                    (fun j ↦ P.i₀ - m < j) := by
                  simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [hins, Finset.sum_insert hnot, add_comm]
                simp only [hℓ, ↓reduceIte]
              · have heqS : (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter
                      (fun j ↦ P.i₀ - (m + 1) < j) =
                    (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter (fun j ↦ P.i₀ - m < j) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [heqS]
                simp only [hℓ, ↓reduceIte, add_zero]
      · -- Invariant (A) for `1 ≤ j ≤ P.i₀`: endpoints of `T` (`j ≤ jCur`) are untouched!
        intro j hj1' hj2' T
        refine ⟨fun h ↦ by omega, fun hj_le v hvT hvNotInt b ↦ ?_⟩
        have hj_le_cur : j ≤ jCur := by omega
        refine (houtNext (v, b) fun T₀ _ hvBuf ↦ ?_).trans
          ((hA j hj1' hj2' T).2 (by omega) v hvT hvNotInt b)
        have hvBuf' := (mem_siteQubits (q := P.q)).mp hvBuf
        by_cases hline : segGridLine sh T₀ = segGridLine sh T
        · -- Same line: `v` is an endpoint of `T` (level `j < jCur`), so `v` is also an endpoint
          -- of some level-`jCur` segment (never in `segInterior sh T₀` nor off-line buffer)!
          by_cases hvT0 : v ∈ segSites sh T₀
          · have hvInt0 : v ∈ segInterior sh T₀ := by
              rw [← segBuffer_inter_segSites sh hj1 hj2 T₀]
              exact Finset.mem_inter.mpr ⟨hvBuf', hvT0⟩
            obtain ⟨t₀, ht0a, ht0b, heq0⟩ := (mem_segInterior sh T₀).mp hvInt0
            obtain ⟨t, ht, heqT⟩ := (mem_segSites sh T).mp hvT
            have ht_end : t = 0 ∨ t = P.sideLen j := by
              by_contra h
              push Not at h
              exact hvNotInt ((mem_segInterior sh T).mpr ⟨t, by omega, by omega, heqT⟩)
            have hho : T₀.orient = T.orient := by
              have := congrArg GridLine.orient hline; simpa [segGridLine_orient] using this
            obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen (by omega : j ≤ jCur) hj2
            have hcontra : ∀ (orig : ℕ),
                (((orig + T₀.segPos.val * P.sideLen jCur + t₀ : ℕ) : ZMod P.L) =
                  ((orig + T.segPos.val * P.sideLen j + t : ℕ) : ZMod P.L)) → False := by
              intro orig h
              have hZ : (P.L : ℤ) ∣ (((orig + T₀.segPos.val * P.sideLen jCur + t₀ : ℕ) : ℤ) -
                  ((orig + T.segPos.val * P.sideLen j + t : ℕ) : ℤ)) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast at h ⊢; exact sub_eq_zero.mpr h
              have hsj : (P.sideLen jCur : ℤ) ∣ (P.L : ℤ) := Int.ofNat_dvd.mpr (P.sideLen_dvd_L hj2)
              have h1 : (P.sideLen jCur : ℤ) ∣
                  ((T₀.segPos.val * P.sideLen jCur : ℕ) : ℤ) + (t₀ : ℤ) -
                  ((T.segPos.val * P.sideLen j + t : ℕ) : ℤ) := by
                convert hsj.trans hZ using 1; push_cast; ring
              have h2 : (P.sideLen jCur : ℤ) ∣ ((T₀.segPos.val * P.sideLen jCur : ℕ) : ℤ) -
                  ((T.segPos.val * P.sideLen j + t : ℕ) : ℤ) := by
                rcases ht_end with rfl | rfl
                · rw [hr]; push_cast
                  exact dvd_sub ⟨(T₀.segPos.val : ℤ), by ring⟩
                    ⟨(T.segPos.val : ℤ) * (r : ℤ), by ring⟩
                · rw [hr]; push_cast
                  exact dvd_sub ⟨(T₀.segPos.val : ℤ), by ring⟩
                    ⟨((T.segPos.val : ℤ) + 1) * (r : ℤ), by ring⟩
              have ht0dvd : P.sideLen jCur ∣ t₀ := Int.ofNat_dvd.mp (by simpa using dvd_sub h1 h2)
              have := Nat.le_of_dvd ht0a ht0dvd
              omega
            cases ho : T₀.orient
            · have hx := congrArg Prod.fst (heq0.trans heqT.symm)
              rw [segPoint_of_horiz sh ho, segPoint_of_horiz sh (hho.symm.trans ho)] at hx
              exact hcontra sh.xOriginNat hx
            · have hy := congrArg Prod.snd (heq0.trans heqT.symm)
              rw [segPoint_of_vert sh ho, segPoint_of_vert sh (hho.symm.trans ho)] at hy
              exact hcontra sh.yOriginNat hy
          · exact Finset.disjoint_left.mp
              (buffer_disjoint_of_level_ge sh (by omega) (by omega) hj2 T T₀)
              (Finset.mem_sdiff.mpr ⟨hvBuf', hvT0⟩) hvT
        · exact Finset.disjoint_left.mp
            (segBuffer_disjoint_lowerLevel_ne_line sh hj1' (by omega) hj2 T T₀ hline) hvBuf' hvT
      · -- Invariant (B) for `P.i₀ - (m + 1) < j ≤ P.i₀` (i.e. `j = jCur` or `j > jCur`)
        intro j hj1' hj2' T
        by_cases hjeq : j = jCur
        · subst hjeq
          have hsubm : P.i₀ - jCur = m := by omega
          have hwt_le_res : (errorSupport eNext ∩ siteQubits P.q (segInterior sh T)).card ≤
              (treeNode sh.c sh.d e₀ (segGridLine sh T)
                (perpCoarseShift sh (segGridLine sh T)) β τ m T.segPos.val).2.2.1 := by
            by_cases hTmk : isMk T = true
            · have hTM : T ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTmk⟩
              have hres_eq : (treeNode sh.c sh.d e₀ (segGridLine sh T)
                  (perpCoarseShift sh (segGridLine sh T)) β τ m T.segPos.val).2.2.1 = β := by
                cases m with
                | zero =>
                  simp only [isMk, treeNode_zero, decide_eq_true_eq] at hTmk ⊢
                  simp [hTmk]
                | succ m' =>
                  simp only [isMk, treeNode_succ, decide_eq_true_eq] at hTmk ⊢
                  simp [hTmk]
              rw [hres_eq]
              exact hpatNext T hTM
            · have hTNotM : T ∉ M := fun h ↦ hTmk (Finset.mem_filter.mp h).2
              rw [hunNext T hTNotM]
              -- Since `T` is NOT marked, `resWt = candWt`, and `|eCur ∩ T^\circ| ≤ candWt`!
              cases m with
              | zero =>
                rw [(hA P.i₀ (by omega) le_rfl T).1 rfl, segInterior_eq_lineSegInt sh hj2 T]
                simp only [isMk, treeNode_zero, decide_eq_true_eq] at hTmk ⊢
                simp only [hTmk, ↓reduceIte]
                exact le_rfl
              | succ m' =>
                have hjCur_lt : jCur < P.i₀ := by omega
                have hpart := lineSegInt_partition sh.c sh.d (segGridLine sh T)
                  (perpCoarseShift sh (segGridLine sh T)) hj1 hjCur_lt T.segPos.val
                let TL : Segment P.toGridSpec (jCur + 1) :=
                  ⟨T.orient, ⟨2 * T.linePos.val, by have := T.linePos.isLt; rw [pow_succ]; omega⟩,
                    ⟨2 * T.segPos.val, by have := T.segPos.isLt; rw [pow_succ]; omega⟩⟩
                let TR : Segment P.toGridSpec (jCur + 1) :=
                  ⟨T.orient, ⟨2 * T.linePos.val, by have := T.linePos.isLt; rw [pow_succ]; omega⟩,
                    ⟨2 * T.segPos.val + 1, by have := T.segPos.isLt; rw [pow_succ]; omega⟩⟩
                have hGL_eq : ∀ (pos' : Fin (2 ^ (jCur + 1))),
                    segGridLine sh ⟨T.orient,
                      ⟨2 * T.linePos.val, by have := T.linePos.isLt; rw [pow_succ]; omega⟩,
                      pos'⟩ = segGridLine sh T := by
                  intro pos'
                  have hpow : 2 * 2 ^ (P.i₀ - (jCur + 1)) = 2 ^ (P.i₀ - jCur) := by
                    have : P.i₀ - jCur = (P.i₀ - (jCur + 1)) + 1 := by omega
                    rw [this, pow_succ, mul_comm]
                  have hmul : (2 * T.linePos.val) * 2 ^ (P.i₀ - (jCur + 1)) =
                      T.linePos.val * 2 ^ (P.i₀ - jCur) := by rw [← hpow]; ring
                  cases ho : T.orient
                  · rw [segGridLine_of_horiz sh ho, segGridLine_horiz]; simp [hmul]
                  · rw [segGridLine_of_vert sh ho, segGridLine_vert]; simp [hmul]
                have hTL_gl : segGridLine sh TL = segGridLine sh T := hGL_eq _
                have hTR_gl : segGridLine sh TR = segGridLine sh T := hGL_eq _
                have hmid_mem_TL : lineSegMid sh.c sh.d (segGridLine sh T)
                    (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val ∈ segSites sh TL := by
                  have hs2 := P.sideLen_eq_two_mul_succ hjCur_lt
                  refine (mem_segSites sh TL).mpr ⟨P.sideLen (jCur + 1), le_rfl, ?_⟩
                  have hline_L := segSites_subset_lineSites sh (by omega) TL
                    ((mem_segSites sh TL).mpr ⟨0, Nat.zero_le _, rfl⟩)
                  rw [hTL_gl, mem_lineSites] at hline_L
                  cases ho : T.orient
                  · have hgo : (segGridLine sh T).orient = .horiz := by rw [segGridLine_orient, ho]
                    rw [hgo] at hline_L
                    rw [segPoint_of_horiz sh (show TL.orient = .horiz from ho)] at hline_L ⊢
                    rw [lineSegMid_of_horiz sh.c sh.d hgo, perpCoarseShift_of_horiz sh hgo]
                    simp only [TL, Shift.xOriginNat_eq] at hline_L ⊢
                    refine Prod.ext ?_ hline_L
                    dsimp only; congr 1; rw [hs2]; ring
                  · have hgo : (segGridLine sh T).orient = .vert := by rw [segGridLine_orient, ho]
                    rw [hgo] at hline_L
                    rw [segPoint_of_vert sh (show TL.orient = .vert from ho)] at hline_L ⊢
                    rw [lineSegMid_of_vert sh.c sh.d hgo, perpCoarseShift_of_vert sh hgo]
                    simp only [TL, Shift.yOriginNat_eq] at hline_L ⊢
                    refine Prod.ext hline_L ?_
                    dsimp only; congr 1; rw [hs2]; ring
                have hmid_not_int_TL : lineSegMid sh.c sh.d (segGridLine sh T)
                    (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val ∉
                    segInterior sh TL := by
                  rw [segInterior_eq_lineSegInt sh (by omega) TL, hTL_gl]
                  exact Finset.disjoint_singleton_right.mp hpart.2.1
                have hmid_eq : (errorSupport eCur ∩ siteQubits P.q
                    {lineSegMid sh.c sh.d (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}).card ≤
                    (errorSupport e₀ ∩ siteQubits P.q
                    {lineSegMid sh.c sh.d (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}).card := by
                  refine le_of_eq (congrArg Finset.card ?_)
                  ext ⟨v, b⟩
                  simp only [Finset.mem_inter, mem_siteQubits, Finset.mem_singleton]
                  refine and_congr_left fun hv ↦ ?_
                  subst hv
                  exact (hA (jCur + 1) (by omega) (by omega) TL).2 (by omega) _
                    hmid_mem_TL hmid_not_int_TL b
                have hL_le := (hB (jCur + 1) (by omega) (by omega) TL).1 (by omega)
                have hR_le := (hB (jCur + 1) (by omega) (by omega) TR).1 (by omega)
                rw [segInterior_eq_lineSegInt sh hj2 T, hpart.1]
                have hun_sub : errorSupport eCur ∩ siteQubits P.q
                    (lineSegInt sh.c sh.d (segGridLine sh T)
                        (perpCoarseShift sh (segGridLine sh T)) (jCur + 1) (2 * T.segPos.val) ∪
                      {lineSegMid sh.c sh.d (segGridLine sh T)
                        (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val} ∪
                      lineSegInt sh.c sh.d (segGridLine sh T)
                        (perpCoarseShift sh (segGridLine sh T)) (jCur + 1) (2 * T.segPos.val + 1)) ⊆
                    (errorSupport eCur ∩ siteQubits P.q (segInterior sh TL)) ∪
                    (errorSupport eCur ∩ siteQubits P.q
                      {lineSegMid sh.c sh.d (segGridLine sh T)
                        (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}) ∪
                    (errorSupport eCur ∩ siteQubits P.q (segInterior sh TR)) := by
                  intro ⟨v, b⟩ hv
                  rw [Finset.mem_inter, mem_siteQubits] at hv
                  simp only [Finset.mem_union, Finset.mem_inter, mem_siteQubits,
                    segInterior_eq_lineSegInt sh (by omega) TL,
                    segInterior_eq_lineSegInt sh (by omega) TR, hTL_gl, hTR_gl]
                  rcases Finset.mem_union.mp hv.2 with h1 | h2
                  · rcases Finset.mem_union.mp h1 with hL | hM
                    · exact Or.inl (Or.inl ⟨hv.1, hL⟩)
                    · exact Or.inl (Or.inr ⟨hv.1, hM⟩)
                  · exact Or.inr ⟨hv.1, h2⟩
                have hres_eq : (treeNode sh.c sh.d e₀ (segGridLine sh T)
                    (perpCoarseShift sh (segGridLine sh T)) β τ (m' + 1) T.segPos.val).2.2.1 =
                    (treeNode sh.c sh.d e₀ (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) β τ m' (2 * T.segPos.val)).2.2.1 +
                    (errorSupport e₀ ∩ siteQubits P.q
                      {lineSegMid sh.c sh.d (segGridLine sh T)
                        (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}).card +
                    (treeNode sh.c sh.d e₀ (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) β τ m'
                        (2 * T.segPos.val + 1)).2.2.1 := by
                  have hjEq : P.i₀ - (m' + 1) = jCur := by omega
                  let Lnode := treeNode sh.c sh.d e₀ (segGridLine sh T)
                    (perpCoarseShift sh (segGridLine sh T)) β τ m' (2 * T.segPos.val)
                  let Rnode := treeNode sh.c sh.d e₀ (segGridLine sh T)
                    (perpCoarseShift sh (segGridLine sh T)) β τ m' (2 * T.segPos.val + 1)
                  let midW := (errorSupport e₀ ∩ siteQubits P.q
                    {lineSegMid sh.c sh.d (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) (P.i₀ - (m' + 1)) T.segPos.val}).card
                  let w := Lnode.2.2.1 + midW + Rnode.2.2.1
                  have hmk_eq : isMk T = decide (τ < w) := rfl
                  have hres_def : (treeNode sh.c sh.d e₀ (segGridLine sh T)
                      (perpCoarseShift sh (segGridLine sh T)) β τ (m' + 1) T.segPos.val).2.2.1 =
                      if decide (τ < w) then β else w := rfl
                  rw [hmk_eq, decide_eq_true_eq] at hTmk
                  rw [hres_def]
                  simp only [decide_eq_true_eq, hTmk, ↓reduceIte]
                  simp only [w, Lnode, Rnode, midW, hjEq]
                have hsubm' : P.i₀ - (jCur + 1) = m' := by omega
                rw [hTL_gl, hsubm'] at hL_le
                rw [hTR_gl, hsubm'] at hR_le
                dsimp only [TL, TR] at hL_le hR_le
                rw [hres_eq]
                calc _ ≤ ((errorSupport eCur ∩ siteQubits P.q (segInterior sh TL)) ∪
                        (errorSupport eCur ∩ siteQubits P.q
                          {lineSegMid sh.c sh.d (segGridLine sh T)
                            (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}) ∪
                        (errorSupport eCur ∩ siteQubits P.q (segInterior sh TR))).card :=
                      Finset.card_le_card hun_sub
                  _ ≤ (errorSupport eCur ∩ siteQubits P.q (segInterior sh TL)).card +
                      (errorSupport eCur ∩ siteQubits P.q
                        {lineSegMid sh.c sh.d (segGridLine sh T)
                          (perpCoarseShift sh (segGridLine sh T)) jCur T.segPos.val}).card +
                      (errorSupport eCur ∩ siteQubits P.q (segInterior sh TR)).card :=
                      (Finset.card_union_le _ _).trans
                        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
                  _ ≤ _ := Nat.add_le_add (Nat.add_le_add hL_le hmid_eq) hR_le
          refine ⟨fun _ ↦ by simpa [hsubm] using hwt_le_res, ?_⟩
          refine (Finset.card_le_card (Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := P.q)).mpr
              (Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)).1)).trans ?_
          exact hwt_le_res.trans (treeNode_resWt_le _ _ _ _ _ hβτ _ _)
        · refine ⟨fun h ↦ by omega, hhiNext j (by omega) hj2' T⟩
      · -- Invariant (C)
        intro ℓ; dsimp only
        let k := lineLevel sh.a sh.b ℓ
        refine ⟨fun hk ↦ (hlineNext ℓ (by omega)).trans ((hC ℓ).1 (by omega)), fun hk ↦ ?_⟩
        by_cases hkeq : k = jCur
        · -- `k = jCur`: `hlineNext ℓ` gives `lineCrossings ℓ eNext ≤ lineCrossings ℓ e₀`!
          have hcross : lineCrossings sh.c sh.d ℓ eNext ≤ lineCrossings sh.c sh.d ℓ e₀ :=
            (hlineNext ℓ (by omega)).trans ((hC ℓ).1 (by omega))
          have hpw : (Finset.univ.filter fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ :
              Set (Segment P.toGridSpec k)).PairwiseDisjoint
              (fun T ↦ (errorSupport eNext ∩ siteQubits P.q (segInterior sh T)) \
                P.segPortals sh T) := by
            intro T₁ h1 T₂ h2 hne
            have hdisj := segBuffer_disjoint_segInterior_sameLevel sh (by omega) (by omega) hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ⟨v, b⟩ hv1 hv2
            have hv1' := (mem_siteQubits (q := P.q)).mp
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv1).1).2
            have hv2' := (mem_siteQubits (q := P.q)).mp
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv2).1).2
            exact Finset.disjoint_left.mp hdisj (segInterior_subset_segBuffer sh T₁ hv1') hv2'
          have hbi_sub : (Finset.univ.filter fun T : Segment P.toGridSpec k ↦
                segGridLine sh T = ℓ).biUnion
              (fun T ↦ (errorSupport eNext ∩ siteQubits P.q (segInterior sh T)) \
                P.segPortals sh T) ⊆
              errorSupport eNext ∩ siteQubits P.q (lineSites sh.c sh.d ℓ) := by
            refine Finset.biUnion_subset.mpr fun T hT ⟨v, b⟩ hv ↦ ?_
            have hv1 := Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1
            rw [Finset.mem_inter, mem_siteQubits]
            exact ⟨hv1.1, (Finset.mem_filter.mp hT).2 ▸
              segSites_subset_lineSites sh (by omega) T
                (segInterior_subset_segSites sh T ((mem_siteQubits (q := P.q)).mp hv1.2))⟩
          calc _ = ((Finset.univ.filter fun T : Segment P.toGridSpec k ↦
                      segGridLine sh T = ℓ).biUnion
                    (fun T ↦ (errorSupport eNext ∩ siteQubits P.q (segInterior sh T)) \
                      P.segPortals sh T)).card := (Finset.card_biUnion hpw).symm
            _ ≤ (errorSupport eNext ∩ siteQubits P.q (lineSites sh.c sh.d ℓ)).card :=
                Finset.card_le_card hbi_sub
            _ = lineCrossings sh.c sh.d ℓ eNext := rfl
            _ ≤ lineCrossings sh.c sh.d ℓ e₀ := hcross
        · -- `k > jCur`: NO segment of level `jCur` lies on `ℓ`, and perpendicular level-`jCur`
          -- buffers only touch `segInterior sh T` inside `segEndPortalSites sh T`.
          have heq_sum :
              (∑ T ∈ Finset.univ.filter (fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ),
                ((errorSupport eNext ∩ siteQubits P.q (segInterior sh T)) \
                  P.segPortals sh T).card) =
              (∑ T ∈ Finset.univ.filter (fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ),
                ((errorSupport eCur ∩ siteQubits P.q (segInterior sh T)) \
                  P.segPortals sh T).card) := by
            refine Finset.sum_congr rfl fun T hT ↦ congrArg Finset.card ?_
            ext ⟨v, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            refine and_congr_left fun hnotP ↦ and_congr_left fun hvInt ↦ ?_
            refine houtNext (v, b) fun T₀ _ hvBuf ↦ ?_
            have hneLine : segGridLine sh T₀ ≠ segGridLine sh T := by
              intro hEq
              have hle := lineLevel_segGridLine_le sh hj1 hj2 T₀
              rw [hEq, (Finset.mem_filter.mp hT).2] at hle
              omega
            have hvEnd := lowerLevel_buffer_inter_segInterior_subset sh hj1 (by omega)
              (lineLevel_mem_Icc sh.a sh.b ℓ).2 T T₀ hneLine
              (Finset.mem_inter.mpr
                ⟨(mem_siteQubits (q := P.q)).mp hvBuf, (mem_siteQubits (q := P.q)).mp hvInt⟩)
            exact hnotP ((PortalSpec.mem_segPortals P sh T).mpr
              (P.segInteriorPortalSites_subset_segPortalSites sh T
                (P.segEndPortalSites_subset_interiorPortals sh T hvEnd)))
          rw [heq_sum]
          exact (hC ℓ).2 (by omega)
  -- Apply `hlevel P.i₀ le_rfl`!
  obtain ⟨e₁, hsyn1, hwt1, _, hB1, hC1⟩ := hlevel P.i₀ le_rfl
  refine ⟨e₁, hsyn1, ?_, ?_, ?_⟩
  · refine hwt1.trans (Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) _)
    have hfilt : (Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀).filter (fun j ↦ P.i₀ - P.i₀ < j) =
        Finset.Icc (lineLevel sh.a sh.b ℓ) P.i₀ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.sub_self]
      have := (lineLevel_mem_Icc sh.a sh.b ℓ).1
      omega
    rw [hfilt]
  · intro i hi1 hi2 T
    exact (hB1 i (by omega) hi2 T).2
  · intro ℓ
    exact (hC1 ℓ).2 (by have := (lineLevel_mem_Icc sh.a sh.b ℓ).1; omega)

end Papers.arxiv_2606_18145
