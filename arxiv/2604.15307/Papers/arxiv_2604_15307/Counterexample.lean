module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2604_15307.WitnessBase

/-!
# Lemma 4.1 Girth-8 Counterexample to Unnegated Active--Latent Mixed-Product Indexing

Two-block Tanner girth-`8` certification lemma and an explicit `(J, L) = (2, 10)` (`M = 5`,
`P = 12`) affine-permutation-matrix (APM) CSS code witnessing that the unnegated mixed-product
residue formula `(J + \ell - i) \bmod (L / 2)` stated in Lemma 4.1 of Kenta Kasai, *Heuristic
Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes*
(`arXiv:2604.15307v1`) fails even on an orthogonal code whose active `X` and `Z` Tanner graphs
both have exact girth `8`.

## Main declarations

* `tannerGraph_egirth_girth_eq_eight`: general Tanner-graph girth-`8` criterion for `2`-block
  matrices whose two check-neighborhood coordinates jointly identify every variable node.
* `lem41CounterexampleFamily` (`AffineAPMFamily 5 12`) and `lem41Code`: the `120`-qubit CSS code
  with `J = 2` active row blocks and `3` latent row blocks.
* `lem41Counterexample_orthog`: active CSS orthogonality `H_X H_Z^{\mathsf T} = 0`.
* `lem41Counterexample_HX_egirth`, `lem41Counterexample_HX_girth`,
  `lem41Counterexample_HZ_egirth`, `lem41Counterexample_HZ_girth`: exact `egirth = 8` and
  `girth = 8` for both `tannerGraph lem41Code.HX` and `tannerGraph lem41Code.HZ`.
* `lem41Counterexample_mixed_product_ne`: explicit entrywise counterexample at
  `(i, \ell) = (0, 0)` and `(0, 3)` showing
  `[H_Z \tilde{H}_X^{\mathsf T}]_{0, 0} \ne \Psi_{(2 + 0) - 0}^{\mathsf T}`.

## Source correspondence

* Lemma 4.1 (`\label{lem:latent-mixed-product-en}`, `ub_en.tex` lines 398--408): active--latent
  mixed-product block formula for `[H_Z \tilde{H}_X^{\mathsf T}]_{i, \ell}`.

## Formalization Notes

* Lemma 4.1 (`\label{lem:latent-mixed-product-en}`, `arXiv:2604.15307v1`, `ub_en.tex` lines
  398--408) writes
  `[H_Z \tilde{H}_X^{\mathsf T}]_{i, \ell} = \Psi_{(J + \ell - i) \bmod (L/2)}^{\mathsf T}`
  instead of `\Psi_{(i - (J + \ell)) \bmod (L/2)}^{\mathsf T}`. On `lem41CounterexampleFamily`
  (`J = 2, M = L / 2 = 5, P = 12`), the code satisfies `H_X H_Z^{\mathsf T} = 0` and exact Tanner
  girth `8` on both `H_X` and `H_Z`, while entry `(0, 3)` of the `(0, 0)` block of
  `H_Z \tilde{H}_X^{\mathsf T}` equals `(\Psi_{0 - 2}^{\mathsf T})_{0, 3} =`
  `(\Psi_3^{\mathsf T})_{0, 3} = 0 \ne 1 = (\Psi_2^{\mathsf T})_{0, 3}`.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Two-block Tanner girth-8 criterion -/

private lemma tannerGraph_walk_isLeft_iff_even {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {u v : Fin m ⊕ Fin n}
    (w : (tannerGraph H).Walk u v) : (u.isLeft = v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj _ ih =>
    have hflip : x.isLeft = !y.isLeft := by
      rcases x <;> rcases y <;> first | rfl | exact hadj.elim
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih, hflip]
    cases y.isLeft <;> cases z.isLeft <;> decide

private lemma two_block_var_step {P n : ℕ} {H : Matrix (Fin (2 * P)) (Fin n) (ZMod 2)}
    {nb : Fin 2 → Fin n → Fin P} (hadj : ∀ c v, H c v = 1 ↔ c.modNat = nb c.divNat v)
    {c₁ c₂ : Fin (2 * P)} {v : Fin n} (h1 : H c₁ v = 1) (h2 : H c₂ v = 1) (hne : c₁ ≠ c₂) :
    c₁.divNat ≠ c₂.divNat := fun heq ↦ hne ((activeRowEquiv 2 P).symm.injective (by
  rw [activeRowEquiv_symm_apply, activeRowEquiv_symm_apply]
  exact Prod.ext heq (by rw [(hadj c₁ v).mp h1, (hadj c₂ v).mp h2, heq])))

private lemma two_block_common_neighbors_eq {P n : ℕ} {H : Matrix (Fin (2 * P)) (Fin n) (ZMod 2)}
    {nb : Fin 2 → Fin n → Fin P} (hadj : ∀ c v, H c v = 1 ↔ c.modNat = nb c.divNat v)
    (hinj : Function.Injective (fun v : Fin n ↦ (nb 0 v, nb 1 v)))
    {c₁ c₂ : Fin (2 * P)} {v₁ v₂ : Fin n} (h11 : H c₁ v₁ = 1) (h21 : H c₂ v₁ = 1)
    (h12 : H c₁ v₂ = 1) (h22 : H c₂ v₂ = 1) (hcne : c₁ ≠ c₂) : v₁ = v₂ := by
  have hblk := two_block_var_step hadj h11 h21 hcne
  have hall : ∀ i : Fin 2, nb i v₁ = nb i v₂ := fun i ↦ by
    by_cases hc : i = c₁.divNat
    · rw [hc, ← (hadj c₁ v₁).mp h11, ← (hadj c₁ v₂).mp h12]
    · have hc2 : i = c₂.divNat := by
        have h1 := Fin.val_ne_of_ne hblk; have h2 := Fin.val_ne_of_ne hc; ext; omega
      rw [hc2, ← (hadj c₂ v₁).mp h21, ← (hadj c₂ v₂).mp h22]
  exact hinj (Prod.ext (hall 0) (hall 1))

/-- Tanner graph extended girth and girth equal `8` for a `2`-block parity-check matrix whose
row-block neighbor map `nb` injects variable nodes into `Fin P × Fin P`, given an explicit
`8`-cycle. -/
theorem tannerGraph_egirth_girth_eq_eight {P n : ℕ}
    (H : Matrix (Fin (2 * P)) (Fin n) (ZMod 2)) (nb : Fin 2 → Fin n → Fin P)
    (hadj : ∀ c v, H c v = 1 ↔ c.modNat = nb c.divNat v)
    (hinj : Function.Injective (fun v : Fin n ↦ (nb 0 v, nb 1 v)))
    {u₀ : Fin (2 * P) ⊕ Fin n} (w₈ : (tannerGraph H).Walk u₀ u₀)
    (hw₈ : w₈.IsCycle ∧ w₈.length = 8) :
    (tannerGraph H).egirth = 8 ∧ (tannerGraph H).girth = 8 := by
  have hle_eg : (8 : ℕ∞) ≤ (tannerGraph H).egirth := by
    rw [SimpleGraph.le_egirth]; intro u w hw
    have h3 : 3 ≤ w.length :=
      Nat.cast_le.mp (le_trans (tannerGraph H).three_le_egirth hw.egirth_le_length)
    have heven := (tannerGraph_walk_isLeft_iff_even w).mp rfl
    have hinl : ∀ {c x}, (tannerGraph H).Adj (.inl c) x → ∃ v, x = .inr v ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl _ => h.elim | .inr v => ⟨v, rfl, h⟩
    have hinr : ∀ {v x}, (tannerGraph H).Adj (.inr v) x → ∃ c, x = .inl c ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl c => ⟨c, rfl, h⟩ | .inr _ => h.elim
    have hne4 : w.length ≠ 4 := fun hlen ↦ by
      rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h30, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
        simp [SimpleGraph.Walk.length_cons] at hlen
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h01).mp hw).1
      simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
        List.not_mem_nil, not_or, not_false_eq_true, and_true] at hp
      rcases u with c₀ | v₀
      · obtain ⟨_, rfl, e01⟩ := hinl h01; obtain ⟨_, rfl, e12⟩ := hinr h12
        obtain ⟨_, rfl, e23⟩ := hinl h23
        exact hp.1.2.1 (congrArg Sum.inr
          (two_block_common_neighbors_eq hadj hinj e01 e12 h30 e23
            fun h ↦ hp.2.1.2 (congrArg Sum.inl h.symm)))
      · obtain ⟨_, rfl, e01⟩ := hinr h01; obtain ⟨_, rfl, e12⟩ := hinl h12
        obtain ⟨_, rfl, e23⟩ := hinr h23
        exact hp.2.1.2 (congrArg Sum.inr
          (two_block_common_neighbors_eq hadj hinj e01 h30 e12 e23
            fun h ↦ hp.1.2.1 (congrArg Sum.inl h)).symm)
    have hne6 : w.length ≠ 6 := fun hlen ↦ by
      rcases w with
        _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h34, _ | ⟨h45, _ | ⟨h50, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [SimpleGraph.Walk.length_cons] at hlen
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h01).mp hw).1
      simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
        List.not_mem_nil, not_or, not_false_eq_true, and_true] at hp
      have hne3 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z ≠ x → False := by decide
      rcases u with c₀ | v₀
      · obtain ⟨_, rfl, e01⟩ := hinl h01; obtain ⟨_, rfl, e12⟩ := hinr h12
        obtain ⟨_, rfl, e23⟩ := hinl h23; obtain ⟨_, rfl, e34⟩ := hinr h34
        obtain ⟨_, rfl, e45⟩ := hinl h45
        exact hne3 _ _ _
          (two_block_var_step hadj e01 e12 fun h ↦ hp.2.1.2.2.2 (congrArg Sum.inl h.symm))
          (two_block_var_step hadj e23 e34 fun h ↦ hp.2.1.2.1 (congrArg Sum.inl h))
          (two_block_var_step hadj e45 h50 fun h ↦ hp.2.2.2.1.2 (congrArg Sum.inl h))
      · obtain ⟨_, rfl, e01⟩ := hinr h01; obtain ⟨_, rfl, e12⟩ := hinl h12
        obtain ⟨_, rfl, e23⟩ := hinr h23; obtain ⟨_, rfl, e34⟩ := hinl h34
        obtain ⟨_, rfl, e45⟩ := hinr h45
        exact hne3 _ _ _ (two_block_var_step hadj e12 e23 fun h ↦ hp.1.2.1 (congrArg Sum.inl h))
          (two_block_var_step hadj e34 e45 fun h ↦ hp.2.2.1.2.1 (congrArg Sum.inl h))
          (two_block_var_step hadj h50 e01 fun h ↦ hp.1.2.2.2.1 (congrArg Sum.inl h.symm))
    obtain ⟨k, hk⟩ := heven; exact Nat.cast_le.mpr (by omega : 8 ≤ w.length)
  have heg : (tannerGraph H).egirth = 8 :=
    le_antisymm (by simpa [hw₈.2] using hw₈.1.egirth_le_length) hle_eg
  refine ⟨heg, le_antisymm
    (by exact_mod_cast heg ▸ (tannerGraph H).natCast_girth_le_egirth) ?_⟩
  obtain ⟨_, w, hw, hgw⟩ := (tannerGraph H).exists_girth_eq_length.mpr fun h ↦ h w₈ hw₈.1
  rw [hgw]; exact Nat.cast_le.mp (heg ▸ hw.egirth_le_length)

/-! ### Girth-8 counterexample to the unnegated mixed-product residue index -/

/-- Explicit `(J, L) = (2, 10)` (`M = 5, P = 12`) affine APM family whose CSS code has orthogonal
active check matrices and girth-8 Tanner graphs, witnessing that the `(0, 0)` block of
`H_Z \tilde{H}_X^{\mathsf T}` has residue `0 - 2 = 3 \pmod 5` rather than
`2 + 0 - 0 = 2 \pmod 5`. -/
def lem41CounterexampleFamily : AffineAPMFamily 5 12 where
  aF u := match u.val with | 0 => Units.mkOfMulEqOne 7 7 (by decide) | _ => 1
  bF u := match u.val with | 0 => 2 | 1 => 7 | 2 => 7 | 3 => 11 | _ => 1
  aG _ := 1
  bG u := match u.val with | 0 => 4 | 1 => 10 | 2 => 7 | 3 => 10 | _ => 8

/-- The `120`-qubit CSS decomposition induced by `lem41CounterexampleFamily` with `J = 2` active
row blocks and `3` latent row blocks. -/
def lem41Code : CSSDecomposition (2 * 12) ((5 - 2) * 12) (2 * 12) ((5 - 2) * 12) (2 * 5 * 12) :=
  lem41CounterexampleFamily.toAPMFamily.toCSSDecomposition 2 (by decide)

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `lem41Code`. -/
theorem lem41Counterexample_orthog : lem41Code.HX * lem41Code.HZ.transpose = 0 :=
  affineAPMFamily_orthog_of_comm lem41CounterexampleFamily 2 (by decide) (by decide)

private def lem41Nb (isX : Bool) (i : Fin 2) (v : Fin (2 * 5 * 12)) : Fin 12 :=
  if isX then evalAffInv lem41CounterexampleFamily (decide (v.divNat.divNat = 0))
    ((v.divNat.modNat.val : ZMod 5) - (i.val : ZMod 5)) v.modNat
  else evalAff lem41CounterexampleFamily (decide (v.divNat.divNat ≠ 0))
    ((i.val : ZMod 5) - (v.divNat.modNat.val : ZMod 5)) v.modNat

private lemma lem41Nb_spec (isX : Bool) (c : Fin (2 * 12)) (v : Fin (2 * 5 * 12)) :
    (if isX then lem41Code.HX else lem41Code.HZ) c v = 1 ↔
      c.modNat = lem41Nb isX c.divNat v := by
  cases isX
  · simp only [lem41Nb, Bool.false_eq_true, ↓reduceIte]
    change (lem41CounterexampleFamily.toAPMFamily.toCSSDecomposition 2 (by decide)).HZ c v = 1 ↔
      _
    rw [affineHZ_apply lem41CounterexampleFamily 2 (by decide) c v]
    exact ite_one_zero_eq_one_iff _ _
  · simp only [lem41Nb, ↓reduceIte]
    change (lem41CounterexampleFamily.toAPMFamily.toCSSDecomposition 2 (by decide)).HX c v = 1 ↔
      _
    rw [APMFamily.toCSSDecomposition_HX, Matrix.submatrix_apply,
      activeRowEquiv_symm_apply, colEquiv_symm_apply]
    by_cases hb : v.divNat.divNat = 0
    · have haff := affinePerm_inv_eq_evalAffInv lem41CounterexampleFamily true
        ((v.divNat.modNat.val : ZMod 5) - (c.divNat.val : ZMod 5)) v.modNat
      simp only [hb, decide_true, APMFamily.HXBlock_apply, APMFamily.HXHatBlock_zero,
        permMatrix_eq_ite, Fin.val_castLE, ↓reduceIte] at haff ⊢
      rw [ite_one_zero_eq_one_iff, eq_comm, ← Equiv.eq_symm_apply]
      change c.modNat = (lem41CounterexampleFamily.toAPMFamily.F _)⁻¹ v.modNat ↔ _; rw [haff]
    · have hb1 : v.divNat.divNat = 1 := Fin.ext (by have := v.divNat.divNat.isLt; omega)
      have haff := affinePerm_inv_eq_evalAffInv lem41CounterexampleFamily false
        ((v.divNat.modNat.val : ZMod 5) - (c.divNat.val : ZMod 5)) v.modNat
      simp only [hb1, APMFamily.HXBlock_apply, APMFamily.HXHatBlock_one, permMatrix_eq_ite,
        Fin.val_castLE, Bool.false_eq_true, ↓reduceIte] at haff ⊢
      rw [ite_one_zero_eq_one_iff, eq_comm, ← Equiv.eq_symm_apply]
      change c.modNat = (lem41CounterexampleFamily.toAPMFamily.G _)⁻¹ v.modNat ↔ _
      rw [haff, show (decide ((1 : Fin 2) = 0)) = false from rfl]

private def lem41Lookup (isX : Bool) (idx : Nat) : Nat :=
  let chunk := if isX then match idx / 24 with
    | 0 => 0x755c41095314246b3200200013745b400052002f6a31021f
    | 1 => 0x430b4916266134002200775e5d4200480025603304211576
    | 2 => 0x4b0c2863360018006d544501004a002762350623176c5f44
    | 3 => 0x2a6538001a006f5647034d0e0029643708190d6e5546004c
    | 4 => 0x3a001c0071583d054f102c6766390a1b0f70573c004e002b
    | _ => 0x1e00735a3f0751122e693000001d1172593e0050002d683b
  else match idx / 24 with
    | 0 => 0x1b3311000900662a56487241001a32105308466529550071
    | 1 => 0x13000b00682c584a74431d353412490a3c672b570073001c
    | 2 => 0x1006a2e5a4c76451f3715004b003e692d590075001e3614
    | 3 => 0x60245c4e6c47213917000300406b2f5b0077002038164d02
    | 4 => 0x5e506e3d233b0d0005006226255d006d00223a0c4f044261
    | _ => 0x703f19310f00070064285452006f0018300e51064463275f
  (chunk >>> (8 * (idx % 24))) % 256

private lemma lem41_egirth_girth (isX : Bool) :
    let H := if isX then lem41Code.HX else lem41Code.HZ
    (tannerGraph H).egirth = 8 ∧ (tannerGraph H).girth = 8 := by
  have hinj : Function.Injective
      (fun v : Fin (2 * 5 * 12) ↦ (lem41Nb isX 0 v, lem41Nb isX 1 v)) := by
    have hleft : ∀ v : Fin (2 * 5 * 12),
        lem41Lookup isX ((lem41Nb isX 0 v).val * 12 + (lem41Nb isX 1 v).val) = v.val := by
      cases isX <;> decide
    intro v₁ v₂ h
    exact Fin.ext ((hleft v₁).symm.trans ((congrArg (lem41Lookup isX) (by
      rw [congrArg (fun p : Fin 12 × Fin 12 ↦ p.1.val) h,
          congrArg (fun p : Fin 12 × Fin 12 ↦ p.2.val) h])).trans (hleft v₂)))
  cases isX
  · let hs := lem41Nb_spec false
    exact tannerGraph_egirth_girth_eq_eight lem41Code.HZ _ hs hinj (mkCycle8 lem41Code.HZ
      (.inl 0) (.inr 8) (.inl 18) (.inr 14) (.inl 10) (.inr 6) (.inl 16) (.inr 101)
      ((hs 0 8).mpr (by decide)) ((hs 18 8).mpr (by decide)) ((hs 18 14).mpr (by decide))
      ((hs 10 14).mpr (by decide)) ((hs 10 6).mpr (by decide)) ((hs 16 6).mpr (by decide))
      ((hs 16 101).mpr (by decide)) ((hs 0 101).mpr (by decide)))
      (isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide))
  · let hs := lem41Nb_spec true
    exact tannerGraph_egirth_girth_eq_eight lem41Code.HX _ hs hinj (mkCycle8 lem41Code.HX
      (.inl 0) (.inr 2) (.inl 13) (.inr 21) (.inl 2) (.inr 4) (.inl 15) (.inr 106)
      ((hs 0 2).mpr (by decide)) ((hs 13 2).mpr (by decide)) ((hs 13 21).mpr (by decide))
      ((hs 2 21).mpr (by decide)) ((hs 2 4).mpr (by decide)) ((hs 15 4).mpr (by decide))
      ((hs 15 106).mpr (by decide)) ((hs 0 106).mpr (by decide)))
      (isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide))

/-- The active `X` Tanner graph of `lem41Code` has extended girth `8`. -/
theorem lem41Counterexample_HX_egirth : (tannerGraph lem41Code.HX).egirth = 8 :=
  (lem41_egirth_girth true).1

/-- The active `X` Tanner graph of `lem41Code` has girth `8`. -/
theorem lem41Counterexample_HX_girth : (tannerGraph lem41Code.HX).girth = 8 :=
  (lem41_egirth_girth true).2

/-- The active `Z` Tanner graph of `lem41Code` has extended girth `8`. -/
theorem lem41Counterexample_HZ_egirth : (tannerGraph lem41Code.HZ).egirth = 8 :=
  (lem41_egirth_girth false).1

/-- The active `Z` Tanner graph of `lem41Code` has girth `8`. -/
theorem lem41Counterexample_HZ_girth : (tannerGraph lem41Code.HZ).girth = 8 :=
  (lem41_egirth_girth false).2

/-- On `lem41CounterexampleFamily` (`J = 2, M = 5, P = 12`), entry `(0, 3)` of the
`(i = 0, l = 0)` block of `H_Z \tilde{H}_X^{\mathsf T}` differs from entry `(0, 3)` of
`\Psi_{(2 + 0) - 0}^{\mathsf T}` (the LHS is `(\Psi_3^{\mathsf T})_{0, 3} = 0`, whereas
`(\Psi_2^{\mathsf T})_{0, 3} = 1`). -/
theorem lem41Counterexample_mixed_product_ne :
    (lem41CounterexampleFamily.toAPMFamily.HZBlock 2 (by decide) *
      (lem41CounterexampleFamily.toAPMFamily.HXLatBlock 2 (by decide)).transpose) (0, 0) (0, 3) ≠
      (lem41CounterexampleFamily.toAPMFamily.psi
        (((2 : ZMod 5) + (0 : ZMod 5)) - (0 : ZMod 5)))ᵀ 0 3 := by
  rw [lem41CounterexampleFamily.toAPMFamily.HZBlock_mul_HXLatBlock_transpose 2 (by decide)
    0 0 0 3, Matrix.transpose_apply, Matrix.transpose_apply, affinePsi_apply, affinePsi_apply]
  decide

end Papers.arxiv_2604_15307

end
