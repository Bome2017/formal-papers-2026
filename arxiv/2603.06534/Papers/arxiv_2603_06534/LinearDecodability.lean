module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2603_06534.DecodabilityModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Lemma 1: Generic Linear Decodability for Asymmetric MIMO Coded Caching

This module proves Lemma 1 (Eq. (5)), establishing that whenever a `(t + 1)`-subset multicast
schedule `𝒮` over `𝒦` satisfies conditions `C₁` and `C₂`, linear zero-forcing decoding of `\beta_k`
parallel streams at every user `k ∈ 𝒦` is achievable for all MIMO channel realizations `H` outside
the zero locus of a nonzero multivariate polynomial in the complex channel entries (hence on a
dense Zariski-open subset and within every set with nonempty interior).

## Main declarations

- `Papers.«arxiv-2603.06534».ChannelCoord`, `channelCoords`, `channelOfCoords`: coordinate
  representation of complex MIMO channel matrices `(H_k)_{k \in \mathcal{K}}`.
- `Papers.«arxiv-2603.06534».linear_decodability_exists_poly`: constructive proof of Lemma 1
  producing a nonzero polynomial `P ∈ ℂ[H]` whose non-vanishing locus guarantees
  `IsLinearlyDecodable L G 𝒦 𝒮 H`.
- `Papers.«arxiv-2603.06534».linear_decodability_dense_zariski`,
  `linear_decodability_of_nonempty_interior`, `linear_decodability_exists_channel`,
  `lemma1_nonempty_witness`: Zariski-open density, intersection with every set having nonempty
  interior, existence of decodable channels, and joint-hypothesis non-vacuity witness.

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Linear_Achievable_Transmission_Schemes.tex`
(Section III, Lemma 1, Eq. (5), lines 145–246, `arXiv:2603.06534v3`).

## Formalization notes

None in the statement of Lemma 1 (proof adapted from `\mathrm{Null}(\bar{\mathbf{H}}_T)`
dimension counting to an explicit Cramer-polynomial Zariski-nonvanishing argument).
-/

public section

namespace Papers.arxiv_2603_06534

open scoped Matrix

/-! ### Channel coordinate space -/

/-- Index type for all complex entries of the MIMO channel matrices `(H_k)_{k \in \mathcal{K}}`. -/
abbrev ChannelCoord {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K)) : Type :=
  ↥𝒦 × Fin G × Fin L

/-- Extract the coordinate vector of channel matrices `(H_k)_{k \in \mathcal{K}}`. -/
def channelCoords {K L G : ℕ} (𝒦 : Finset (Fin K))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) : ChannelCoord L G 𝒦 → ℂ :=
  fun (p : ChannelCoord L G 𝒦) ↦ H p.1.1 p.2.1 p.2.2

@[simp]
lemma channelCoords_apply {K L G : ℕ} (𝒦 : Finset (Fin K))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (k : ↥𝒦) (g : Fin G) (l : Fin L) :
    channelCoords 𝒦 H (k, g, l) = H k.1 g l := by
  rw [channelCoords]

/-- Reconstruct a channel family from its coordinate vector on `𝒦` (zero outside `𝒦`). -/
noncomputable def channelOfCoords {K L G : ℕ} (𝒦 : Finset (Fin K))
    (h : ChannelCoord L G 𝒦 → ℂ) : Fin K → Matrix (Fin G) (Fin L) ℂ :=
  fun k ↦ if hk : k ∈ 𝒦 then fun g l ↦ h (⟨k, hk⟩, g, l) else 0

@[simp]
lemma channelOfCoords_apply_of_mem {K L G : ℕ} (𝒦 : Finset (Fin K))
    (h : ChannelCoord L G 𝒦 → ℂ) {k : Fin K} (hk : k ∈ 𝒦) (g : Fin G) (l : Fin L) :
    channelOfCoords 𝒦 h k g l = h (⟨k, hk⟩, g, l) := by
  simp only [channelOfCoords, hk, ↓reduceDIte]

@[simp]
lemma channelCoords_channelOfCoords {K L G : ℕ} (𝒦 : Finset (Fin K))
    (h : ChannelCoord L G 𝒦 → ℂ) :
    channelCoords 𝒦 (channelOfCoords 𝒦 h) = h := by
  ext ⟨k, g, l⟩
  simp [channelCoords_apply, channelOfCoords_apply_of_mem]

/-! ### Constructive Cramer-polynomial proof of Lemma 1 -/

private noncomputable def rxTruncMat {G b : ℕ} : Matrix (Fin G) (Fin b) ℂ :=
  fun r c ↦ if (r : ℕ) = (c : ℕ) then 1 else 0

private lemma rxTruncMat_conjTranspose_mul {G b L : ℕ} (hb : b ≤ G)
    (A : Matrix (Fin G) (Fin L) ℂ) (i : Fin b) (l : Fin L) :
    ((rxTruncMat (G := G) (b := b))ᴴ * A) i l = A (Fin.castLE hb i) l := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rxTruncMat]
  have hsing : ∀ r : Fin G,
      star (if (r : ℕ) = (i : ℕ) then (1 : ℂ) else 0) * A r l =
        if r = Fin.castLE hb i then A r l else 0 := by
    intro r
    by_cases hr : r = Fin.castLE hb i
    · subst hr
      simp
    · have hne : (r : ℕ) ≠ (i : ℕ) := fun hval ↦ hr (Fin.ext hval)
      simp [hne, hr]
  have hsum : (∑ r : Fin G,
      star (if (r : ℕ) = (i : ℕ) then (1 : ℂ) else 0) * A r l) =
      ∑ r : Fin G, if r = Fin.castLE hb i then A r l else 0 :=
    Finset.sum_congr rfl fun r _ ↦ hsing r
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma equivIntfChan_apply' {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : ∀ k : ↥𝒦, Matrix (Fin G) (Fin (userStreamCount 𝒮 k.1)) ℂ)
    (T : Finset (Fin K)) (r : IntfRowIdx 𝒦 𝒮 T) (c : Fin L) :
    equivIntfChan 𝒦 𝒮 H U T r c =
      ((U ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩)ᴴ * H r.1.1) r.2 c := by
  rcases r with ⟨k', j⟩
  exact equivIntfChan_apply 𝒦 𝒮 H U T k' j c

private abbrev NonGroupStream {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    Type :=
  {s : StreamIdx 𝒮 // s.1.1 ≠ T}

private abbrev GroupStream {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    Type :=
  {s : StreamIdx 𝒮 // s.1.1 = T}

private lemma card_groupStream {K : ℕ} (𝒮 : Multiset (Finset (Fin K))) (T : Finset (Fin K)) :
    Fintype.card (GroupStream 𝒮 T) = 𝒮.count T := by
  classical
  by_cases hT : T ∈ 𝒮.toFinset
  · have e : GroupStream 𝒮 T ≃ Fin (𝒮.count T) :=
      { toFun := fun s ↦ cast (by rw [s.2]) s.1.2
        invFun := fun q ↦ ⟨⟨⟨T, hT⟩, q⟩, rfl⟩
        left_inv := fun ⟨⟨⟨T', hT'⟩, q⟩, hEq⟩ ↦ by
          dsimp only at hEq
          subst hEq
          rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  · have hc : 𝒮.count T = 0 := Multiset.count_eq_zero.mpr (by simpa using hT)
    have : IsEmpty (GroupStream 𝒮 T) := ⟨fun ⟨⟨⟨_, hT'⟩, _⟩, hEq⟩ ↦ hT (hEq ▸ hT')⟩
    rw [Fintype.card_eq_zero, hc]

private lemma card_nonGroupStream_add_count {K : ℕ} (𝒮 : Multiset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    Fintype.card (NonGroupStream 𝒮 T) + 𝒮.count T = 𝒮.card := by
  classical
  have hsum : Fintype.card (GroupStream 𝒮 T) + Fintype.card (NonGroupStream 𝒮 T) =
      Fintype.card (StreamIdx 𝒮) := by
    have e : GroupStream 𝒮 T ⊕ NonGroupStream 𝒮 T ≃ StreamIdx 𝒮 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun s ↦ if h : s.1.1 = T then Sum.inl ⟨s, h⟩ else Sum.inr ⟨s, h⟩
        left_inv := fun x ↦ by
          cases x with
          | inl s => simp [s.2]
          | inr s => simp [s.2]
        right_inv := fun s ↦ by by_cases h : s.1.1 = T <;> simp [h] }
    rw [← Fintype.card_sum, Fintype.card_congr e]
  rw [card_groupStream, card_streamIdx_eq] at hsum
  omega

private noncomputable def streamA0Mat {K L : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K)))
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L) (k : ↥𝒦)
    (Q : ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ) :
    Matrix (Fin (userStreamCount 𝒮 k.1)) (Fin L) ℂ :=
  fun i l ↦
    match txEquiv.symm l with
    | Sum.inl s => if s = (streamOfUserRow 𝒮 k.1 i).1 then 1 else 0
    | Sum.inr e => Q k i e

private noncomputable def chanH0 {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K)))
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L)
    (Q : ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ) :
    Fin K → Matrix (Fin G) (Fin L) ℂ :=
  fun k ↦
    if hk : k ∈ 𝒦 then
      fun g l ↦
        if hg : (g : ℕ) < userStreamCount 𝒮 k then
          streamA0Mat 𝒦 𝒮 txEquiv ⟨k, hk⟩ Q ⟨g, hg⟩ l
        else 0
    else 0

private lemma rxTrunc_mul_chanH0 {K L G : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hC2 : CondC2 G 𝒦 𝒮)
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L)
    (Q : ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ)
    (k : ↥𝒦) (i : Fin (userStreamCount 𝒮 k.1)) (l : Fin L) :
    ((rxTruncMat (G := G) (b := userStreamCount 𝒮 k.1))ᴴ *
      chanH0 (G := G) 𝒦 𝒮 txEquiv Q k.1) i l = streamA0Mat 𝒦 𝒮 txEquiv k Q i l := by
  have hkG : userStreamCount 𝒮 k.1 ≤ G := (condC2_iff G 𝒦 𝒮).mp hC2 k.1 k.2
  rw [rxTruncMat_conjTranspose_mul hkG]
  simp only [chanH0, k.2, ↓reduceDIte, Fin.val_castLE, i.isLt, Fin.eta]

private noncomputable def repUserOfNonGroup {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset) (s : NonGroupStream 𝒮 T.1) : ↥(𝒦 \ T.1) :=
  have hTmem : T.1 ∈ 𝒮 := Multiset.mem_toFinset.mp T.2
  have hsMem : s.1.1.1 ∈ 𝒮 := Multiset.mem_toFinset.mp s.1.1.2
  have hTc : T.1.card = t + 1 := ((validGroupSet_iff t 𝒦 𝒮).mp hvalid T.1 hTmem).2
  have hsc : s.1.1.1.card = t + 1 := ((validGroupSet_iff t 𝒦 𝒮).mp hvalid s.1.1.1 hsMem).2
  have hnss : ¬ s.1.1.1 ⊆ T.1 := fun hsub ↦
    s.2 (Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hsc]))
  let k' := Classical.choose (Finset.not_subset.mp hnss)
  have hk' : k' ∈ s.1.1.1 ∧ k' ∉ T.1 := Classical.choose_spec (Finset.not_subset.mp hnss)
  ⟨k', Finset.mem_sdiff.mpr ⟨((validGroupSet_iff t 𝒦 𝒮).mp hvalid s.1.1.1 hsMem).1 hk'.1, hk'.2⟩⟩

private lemma repUserOfNonGroup_mem {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset) (s : NonGroupStream 𝒮 T.1) :
    (repUserOfNonGroup hvalid T s).1 ∈ s.1.1.1 := by
  classical
  dsimp only [repUserOfNonGroup]
  have hTmem : T.1 ∈ 𝒮 := Multiset.mem_toFinset.mp T.2
  have hsMem : s.1.1.1 ∈ 𝒮 := Multiset.mem_toFinset.mp s.1.1.2
  have hnss : ¬ s.1.1.1 ⊆ T.1 := fun hsub ↦
    s.2 (Finset.eq_of_subset_of_card_le hsub
      (by rw [((validGroupSet_iff t 𝒦 𝒮).mp hvalid T.1 hTmem).2,
        ((validGroupSet_iff t 𝒦 𝒮).mp hvalid s.1.1.1 hsMem).2]))
  exact (Classical.choose_spec (Finset.not_subset.mp hnss)).1

private noncomputable def repIntfRow {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset) (s : NonGroupStream 𝒮 T.1) : IntfRowIdx 𝒦 𝒮 T.1 :=
  let u := repUserOfNonGroup hvalid T s
  ⟨u, (streamOfUserRow 𝒮 u.1).symm ⟨s.1, repUserOfNonGroup_mem hvalid T s⟩⟩

private lemma streamOfUserRow_repIntfRow {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset) (s : NonGroupStream 𝒮 T.1) :
    (streamOfUserRow 𝒮 (repIntfRow hvalid T s).1.1 (repIntfRow hvalid T s).2).1 = s.1 := by
  change ((streamOfUserRow 𝒮 (repUserOfNonGroup hvalid T s).1)
    ((streamOfUserRow 𝒮 (repUserOfNonGroup hvalid T s).1).symm
      ⟨s.1, repUserOfNonGroup_mem hvalid T s⟩)).1 = s.1
  rw [Equiv.apply_symm_apply]

private lemma repIntfRow_injective {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset) : Function.Injective (repIntfRow hvalid T) := by
  intro s₁ s₂ heq
  have h1 := streamOfUserRow_repIntfRow hvalid T s₁
  have h2 := streamOfUserRow_repIntfRow hvalid T s₂
  have h3 := congrArg (fun r : IntfRowIdx 𝒦 𝒮 T.1 ↦ (streamOfUserRow 𝒮 r.1.1 r.2).1) heq
  exact Subtype.ext (h1.symm.trans (h3.trans h2))

private noncomputable def mkRowEquiv {K t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮) (T : ↥𝒮.toFinset) :
    NonGroupStream 𝒮 T.1 ⊕
      {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ≃
      IntfRowIdx 𝒦 𝒮 T.1 :=
  ((Equiv.ofInjective (repIntfRow hvalid T) (repIntfRow_injective hvalid T)).sumCongr
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range (repIntfRow hvalid T)))

private noncomputable def mkColEmb {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L) (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card)) :
    NonGroupStream 𝒮 T.1 ⊕
      {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪ Fin L where
  toFun := Sum.elim (fun s ↦ txEquiv (Sum.inl s.1)) (fun nr ↦ txEquiv (Sum.inr (nonRepCol nr)))
  inj' a b hab := by
    cases a with
    | inl sa =>
        cases b with
        | inl sb => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (txEquiv.injective hab)))
        | inr nrb =>
            have h := txEquiv.injective hab
            cases h
    | inr nra =>
        cases b with
        | inl sb =>
            have h := txEquiv.injective hab
            cases h
        | inr nrb =>
            exact congrArg Sum.inr (nonRepCol.injective (Sum.inr.inj (txEquiv.injective hab)))

private lemma mkColEmb_inl {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L) (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card)) (s : NonGroupStream 𝒮 T.1) :
    mkColEmb hvalid txEquiv T nonRepCol (Sum.inl s) = txEquiv (Sum.inl s.1) := rfl

private lemma mkColEmb_inr {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L) (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card))
    (nr : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)}) :
    mkColEmb hvalid txEquiv T nonRepCol (Sum.inr nr) = txEquiv (Sum.inr (nonRepCol nr)) := rfl

private noncomputable def witnessForGroup {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card)) :
    ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ :=
  fun u i e ↦
    if hu : u.1 ∉ T.1 then
      let r : IntfRowIdx 𝒦 𝒮 T.1 := ⟨⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩, i⟩
      if hr : r ∉ Set.range (repIntfRow hvalid T) then
        if e = nonRepCol ⟨r, hr⟩ then 1 else 0
      else 0
    else 0

private lemma witnessForGroup_rep {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card))
    (sa : NonGroupStream 𝒮 T.1) (e : Fin (L - 𝒮.card)) :
    let r := repIntfRow hvalid T sa
    witnessForGroup hvalid T nonRepCol ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩ r.2 e = 0 := by
  intro r
  unfold witnessForGroup
  dsimp only
  have hmemU : r.1.1 ∉ T.1 := (Finset.mem_sdiff.mp r.1.2).2
  have hrw : (⟨⟨r.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp r.1.2).1, hmemU⟩⟩, r.2⟩ :
      IntfRowIdx 𝒦 𝒮 T.1) = r := by
    ext <;> rfl
  have hrange : (⟨⟨r.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp r.1.2).1, hmemU⟩⟩, r.2⟩ :
      IntfRowIdx 𝒦 𝒮 T.1) ∈ Set.range (repIntfRow hvalid T) := by
    rw [hrw]
    exact ⟨sa, rfl⟩
  split_ifs
  rfl

private lemma witnessForGroup_nonRep {K L t : ℕ} {𝒦 : Finset (Fin K)}
    {𝒮 : Multiset (Finset (Fin K))} (hvalid : ValidGroupSet t 𝒦 𝒮)
    (T : ↥𝒮.toFinset)
    (nonRepCol : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪
      Fin (L - 𝒮.card))
    (nra : {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)})
    (e : Fin (L - 𝒮.card)) :
    witnessForGroup hvalid T nonRepCol ⟨nra.1.1.1, (Finset.mem_sdiff.mp nra.1.1.2).1⟩ nra.1.2 e =
      if e = nonRepCol nra then 1 else 0 := by
  unfold witnessForGroup
  dsimp only
  have hmemU : nra.1.1.1 ∉ T.1 := (Finset.mem_sdiff.mp nra.1.1.2).2
  have hrw : (⟨⟨nra.1.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp nra.1.1.2).1, hmemU⟩⟩,
      nra.1.2⟩ : IntfRowIdx 𝒦 𝒮 T.1) = nra.1 := by
    ext <;> rfl
  have hnr' : (⟨⟨nra.1.1.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp nra.1.1.2).1, hmemU⟩⟩,
      nra.1.2⟩ : IntfRowIdx 𝒦 𝒮 T.1) ∉ Set.range (repIntfRow hvalid T) := by
    rw [hrw]
    exact nra.2
  rw [dite_eq_left_of_eq_true (eq_true hmemU), dite_eq_left_of_eq_true (eq_true hnr')]

private lemma exists_good_Q {K L G t : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hvalid : ValidGroupSet t 𝒦 𝒮)
    (hC2 : CondC2 G 𝒦 𝒮)
    (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L)
    (nonRepCol : ∀ T : ↥𝒮.toFinset,
      {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ↪ Fin (L - 𝒮.card)) :
    ∃ Q : ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ,
      ∀ T : ↥𝒮.toFinset,
        ((equivIntfChan 𝒦 𝒮 (chanH0 𝒦 𝒮 txEquiv Q)
          (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) T.1).submatrix
            (mkRowEquiv hvalid T) (mkColEmb hvalid txEquiv T (nonRepCol T))).det ≠ 0 := by
  classical
  let τ := Σ u : ↥𝒦, Fin (userStreamCount 𝒮 u.1) × Fin (L - 𝒮.card)
  let evalQ : (τ → ℂ) → ∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ :=
    fun q u i e ↦ q ⟨u, i, e⟩
  let qVec : (∀ u : ↥𝒦, Matrix (Fin (userStreamCount 𝒮 u.1)) (Fin (L - 𝒮.card)) ℂ) → (τ → ℂ) :=
    fun Q x ↦ Q x.1 x.2.1 x.2.2
  let polyMat (T : ↥𝒮.toFinset) : Matrix
      (NonGroupStream 𝒮 T.1 ⊕ {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)})
      (NonGroupStream 𝒮 T.1 ⊕ {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)})
      (MvPolynomial τ ℂ) :=
    Matrix.of fun a b ↦
      let r := mkRowEquiv hvalid T a
      let l := mkColEmb hvalid txEquiv T (nonRepCol T) b
      let u : ↥𝒦 := ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩
      match txEquiv.symm l with
      | Sum.inl s => if s = (streamOfUserRow 𝒮 u.1 r.2).1 then 1 else 0
      | Sum.inr e => MvPolynomial.X ⟨u, r.2, e⟩
  let polyS (T : ↥𝒮.toFinset) : MvPolynomial τ ℂ := (polyMat T).det
  have hEvalPoly : ∀ (T : ↥𝒮.toFinset) (q : τ → ℂ),
      MvPolynomial.eval q (polyS T) =
        ((equivIntfChan 𝒦 𝒮 (chanH0 𝒦 𝒮 txEquiv (evalQ q))
          (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) T.1).submatrix
            (mkRowEquiv hvalid T) (mkColEmb hvalid txEquiv T (nonRepCol T))).det := by
    intro T q
    change (MvPolynomial.eval q : MvPolynomial τ ℂ →+* ℂ) (polyMat T).det = _
    rw [RingHom.map_det]
    congr 1
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    dsimp only [polyMat]
    rw [Matrix.of_apply, Matrix.submatrix_apply, equivIntfChan_apply',
      rxTrunc_mul_chanH0 𝒦 𝒮 hC2]
    dsimp only [streamA0Mat]
    cases hsym : txEquiv.symm (mkColEmb hvalid txEquiv T (nonRepCol T) b) with
    | inl s =>
        dsimp only
        by_cases hs : s = (streamOfUserRow 𝒮 (mkRowEquiv hvalid T a).1.1
            (mkRowEquiv hvalid T a).2).1
        · simp [hs]
        · simp [hs]
    | inr e =>
        dsimp only [evalQ]
        rw [MvPolynomial.eval_X]
  have hne : ∀ T : ↥𝒮.toFinset, polyS T ≠ 0 := by
    intro T hzero
    let Qw := witnessForGroup hvalid T (nonRepCol T)
    have hev := congrArg (MvPolynomial.eval (qVec Qw)) hzero
    rw [map_zero, hEvalPoly T (qVec Qw)] at hev
    let rowEquiv := mkRowEquiv hvalid T
    let colEmb := mkColEmb hvalid txEquiv T (nonRepCol T)
    let subM := (equivIntfChan 𝒦 𝒮 (chanH0 𝒦 𝒮 txEquiv (evalQ (qVec Qw)))
      (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) T.1).submatrix
        rowEquiv colEmb
    have hEqBlock : subM =
        Matrix.fromBlocks (1 : Matrix (NonGroupStream 𝒮 T.1) (NonGroupStream 𝒮 T.1) ℂ) 0
          (subM.submatrix Sum.inr Sum.inl)
          (1 : Matrix {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)}
            {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)} ℂ) := by
      ext a b
      cases a with
      | inl sa =>
          have hrowa : rowEquiv (Sum.inl sa) = repIntfRow hvalid T sa := rfl
          cases b with
          | inl sb =>
              dsimp only [subM]
              rw [Matrix.submatrix_apply, equivIntfChan_apply', rxTrunc_mul_chanH0 𝒦 𝒮 hC2]
              have hcolb : txEquiv.symm (colEmb (Sum.inl sb)) = Sum.inl sb.1 := by
                dsimp only [colEmb]
                rw [mkColEmb_inl, Equiv.symm_apply_apply]
              rw [streamA0Mat, hcolb, hrowa, streamOfUserRow_repIntfRow]
              rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
              by_cases hEq : sa = sb
              · subst hEq; simp
              · have hneS : sb.1 ≠ sa.1 := fun hs ↦ hEq (Subtype.ext hs.symm)
                simp [hEq, hneS]
          | inr nrb =>
              dsimp only [subM]
              rw [Matrix.submatrix_apply, equivIntfChan_apply', rxTrunc_mul_chanH0 𝒦 𝒮 hC2]
              have hcolb : txEquiv.symm (colEmb (Sum.inr nrb)) = Sum.inr (nonRepCol T nrb) := by
                dsimp only [colEmb]
                rw [mkColEmb_inr, Equiv.symm_apply_apply]
              rw [streamA0Mat, hcolb, hrowa, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
              dsimp only [evalQ, qVec, Qw]
              exact witnessForGroup_rep hvalid T (nonRepCol T) sa (nonRepCol T nrb)
      | inr nra =>
          have hrowa : rowEquiv (Sum.inr nra) = nra.1 := rfl
          cases b with
          | inl sb => rfl
          | inr nrb =>
              dsimp only [subM]
              rw [Matrix.submatrix_apply, equivIntfChan_apply', rxTrunc_mul_chanH0 𝒦 𝒮 hC2]
              have hcolb : txEquiv.symm (colEmb (Sum.inr nrb)) = Sum.inr (nonRepCol T nrb) := by
                dsimp only [colEmb]
                rw [mkColEmb_inr, Equiv.symm_apply_apply]
              rw [streamA0Mat, hcolb, hrowa, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
              dsimp only [evalQ, qVec, Qw]
              rw [witnessForGroup_nonRep hvalid T (nonRepCol T) nra (nonRepCol T nrb)]
              by_cases hEq : nra = nrb
              · subst hEq; simp
              · have hneC : nonRepCol T nrb ≠ nonRepCol T nra :=
                  fun heqc ↦ hEq ((nonRepCol T).injective heqc).symm
                simp [hneC, hEq]
    have hdet : subM.det = 1 := by
      rw [hEqBlock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    exact one_ne_zero (hdet.symm.trans hev)
  let polyAll : MvPolynomial τ ℂ := ∏ T : ↥𝒮.toFinset, polyS T
  have hAllNe : polyAll ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro T _
    exact hne T
  have hEx : ∃ q : τ → ℂ, MvPolynomial.eval q polyAll ≠ 0 := by
    by_contra hforall
    push Not at hforall
    exact hAllNe (MvPolynomial.funext hforall)
  obtain ⟨q₀, hq₀⟩ := hEx
  rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hq₀
  exact ⟨evalQ q₀, fun T ↦ by rw [← hEvalPoly T q₀]; exact hq₀ T (Finset.mem_univ T)⟩

private abbrev NonRepRow {K t : ℕ} {𝒦 : Finset (Fin K)} {𝒮 : Multiset (Finset (Fin K))}
    (hvalid : ValidGroupSet t 𝒦 𝒮) (T : ↥𝒮.toFinset) : Type :=
  {r : IntfRowIdx 𝒦 𝒮 T.1 // r ∉ Set.range (repIntfRow hvalid T)}

private abbrev FreeCols {K L t : ℕ} {𝒦 : Finset (Fin K)} {𝒮 : Multiset (Finset (Fin K))}
    (hvalid : ValidGroupSet t 𝒦 𝒮) (txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L)
    (nonRepCol : ∀ T : ↥𝒮.toFinset, NonRepRow hvalid T ↪ Fin (L - 𝒮.card))
    (T : ↥𝒮.toFinset) : Type :=
  {l : Fin L // l ∉ Set.range (mkColEmb hvalid txEquiv T (nonRepCol T))}

private lemma det_ne_zero_of_fromBlocks {m n : Type*} {dn : DecidableEq n}
    {dmn : DecidableEq (m ⊕ n)} {fmn : Fintype (m ⊕ n)}
    {dm' : DecidableEq m} {fm' : Fintype m}
    (M : Matrix (m ⊕ n) (m ⊕ n) ℂ) (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (h : M = Matrix.fromBlocks A B 0 (1 : Matrix n n ℂ))
    (hA : @Matrix.det m dm' fm' ℂ _ A ≠ 0) :
    @Matrix.det (m ⊕ n) dmn fmn ℂ _ M ≠ 0 := by
  have hfn_fin : Finite n :=
    @Finite.of_injective n (m ⊕ n) (Fintype.finite fmn) Sum.inr Sum.inr_injective
  have fn : Fintype n := @Fintype.ofFinite n hfn_fin
  have hd : dmn = @instDecidableEqSum m n dm' dn := Subsingleton.elim _ _
  have hf : fmn = @instFintypeSum m n fm' fn := Subsingleton.elim _ _
  subst hd hf
  rw [h, @Matrix.det_fromBlocks_zero₂₁ m n dn fn dm' fm' ℂ _ A B 1,
    @Matrix.det_one n dn fn ℂ _, mul_one]
  exact hA

private lemma sum_mul_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (i₀ : ι) :
    ∑ b : ι, f b * (Pi.single i₀ (1 : ℂ) : ι → ℂ) b = f i₀ := by
  simp [Pi.single_apply]

/-- **Lemma 1 (Sufficient stream-count decodability condition, Eq. (5))**: If a schedule `𝒮` of
`(t + 1)`-subsets of `𝒦` satisfies conditions `C₁` and `C₂`, there exists a nonzero multivariate
polynomial `P` in the entries of the MIMO channel matrices `(H_k)_{k \in \mathcal{K}}` such that
every channel realization `H` with `P(H) ≠ 0` supports interference-free linear zero-forcing
decoding of `(\beta_k)_{k \in \mathcal{K}}` parallel streams. -/
theorem linear_decodability_exists_poly {K L G t : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hvalid : ValidGroupSet t 𝒦 𝒮)
    (hC1 : CondC1 L 𝒦 𝒮) (hC2 : CondC2 G 𝒦 𝒮) :
    ∃ P : MvPolynomial (ChannelCoord L G 𝒦) ℂ, P ≠ 0 ∧
      ∀ H : Fin K → Matrix (Fin G) (Fin L) ℂ,
        MvPolynomial.eval (channelCoords 𝒦 H) P ≠ 0 → IsLinearlyDecodable L G 𝒦 𝒮 H := by
  classical
  have hML : 𝒮.card ≤ L :=
    card_schedule_le_of_condC1 (fun T hT ↦ ((validGroupSet_iff t 𝒦 𝒮).mp hvalid T hT).1) hC1
  have hcardTx : Fintype.card (StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card)) = Fintype.card (Fin L) := by
    rw [Fintype.card_sum, card_streamIdx_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel' hML]
  let txEquiv : StreamIdx 𝒮 ⊕ Fin (L - 𝒮.card) ≃ Fin L := Fintype.equivOfCardEq hcardTx
  have hNonRepCard : ∀ T : ↥𝒮.toFinset,
      Fintype.card (NonRepRow hvalid T) ≤ L - 𝒮.card := by
    intro T
    have hsplit : Fintype.card (NonGroupStream 𝒮 T.1) +
        Fintype.card (NonRepRow hvalid T) =
        Fintype.card (IntfRowIdx 𝒦 𝒮 T.1) := by
      rw [← Fintype.card_sum, Fintype.card_congr (mkRowEquiv hvalid T)]
    have h1 := card_nonGroupStream_add_count 𝒮 T.1
    have h2 : Fintype.card (IntfRowIdx 𝒦 𝒮 T.1) + 𝒮.count T.1 ≤ L := by
      rw [card_intfRowIdx_eq, ← groupMultiplicity_def]
      exact (condC1_iff L 𝒦 𝒮).mp hC1 T.1 (Multiset.mem_toFinset.mp T.2)
    omega
  let nonRepCol : ∀ T : ↥𝒮.toFinset, NonRepRow hvalid T ↪ Fin (L - 𝒮.card) :=
    fun T ↦ (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hNonRepCard T))
  obtain ⟨Q₀, hQ₀⟩ := exists_good_Q 𝒦 𝒮 hvalid hC2 txEquiv nonRepCol
  let totalEquiv (T : ↥𝒮.toFinset) :
      (NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
        FreeCols hvalid txEquiv nonRepCol T ≃ Fin L :=
    ((Equiv.ofInjective (mkColEmb hvalid txEquiv T (nonRepCol T))
      (mkColEmb hvalid txEquiv T (nonRepCol T)).injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range (mkColEmb hvalid txEquiv T (nonRepCol T))))
  let σ := ChannelCoord L G 𝒦
  let Mpoly (T : ↥𝒮.toFinset) :
      Matrix ((NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
          FreeCols hvalid txEquiv nonRepCol T)
        ((NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
          FreeCols hvalid txEquiv nonRepCol T)
        (MvPolynomial σ ℂ) :=
    Matrix.of fun a b ↦
      let l := totalEquiv T b
      match a with
      | Sum.inl x =>
          let r := mkRowEquiv hvalid T x
          let k' : ↥𝒦 := ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩
          MvPolynomial.X (k', Fin.castLE ((condC2_iff G 𝒦 𝒮).mp hC2 k'.1 k'.2) r.2, l)
      | Sum.inr f => if b = Sum.inr f then 1 else 0
  have hFreeOfStream : ∀ (s : StreamIdx 𝒮),
      txEquiv (Sum.inl s) ∉ Set.range (mkColEmb hvalid txEquiv s.1 (nonRepCol s.1)) := by
    intro s ⟨a, ha⟩
    cases a with
    | inl sa =>
        have h : Sum.inl sa.1 = Sum.inl s := txEquiv.injective ha
        have hs : sa.1 = s := Sum.inl.inj h
        exact sa.2 (congrArg (fun x ↦ x.1.1) hs)
    | inr nr =>
        have h := txEquiv.injective ha
        cases h
  let freeOfStream (s : StreamIdx 𝒮) : FreeCols hvalid txEquiv nonRepCol s.1 :=
    ⟨txEquiv (Sum.inl s), hFreeOfStream s⟩
  let rhsPoly (s : StreamIdx 𝒮) :
      (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
        FreeCols hvalid txEquiv nonRepCol s.1 → MvPolynomial σ ℂ :=
    Pi.single (Sum.inr (freeOfStream s)) 1
  let rhsℂ (s : StreamIdx 𝒮) :
      (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
        FreeCols hvalid txEquiv nonRepCol s.1 → ℂ :=
    Pi.single (Sum.inr (freeOfStream s)) 1
  let wPoly (s : StreamIdx 𝒮) (l : Fin L) : MvPolynomial σ ℂ :=
    (Mpoly s.1).cramer (rhsPoly s) ((totalEquiv s.1).symm l)
  let effPoly (k : ↥𝒦) :
      Matrix (Fin (userStreamCount 𝒮 k.1)) (Fin (userStreamCount 𝒮 k.1)) (MvPolynomial σ ℂ) :=
    Matrix.of fun i j ↦ ∑ l : Fin L,
      MvPolynomial.X (k, Fin.castLE ((condC2_iff G 𝒦 𝒮).mp hC2 k.1 k.2) i, l) *
        wPoly (streamOfUserRow 𝒮 k.1 j).1 l
  let P : MvPolynomial σ ℂ := ∏ k : ↥𝒦, (effPoly k).det
  have hMpolyEval : ∀ (T : ↥𝒮.toFinset) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
      (a b : (NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
        FreeCols hvalid txEquiv nonRepCol T),
      (Mpoly T).map (MvPolynomial.eval (channelCoords 𝒦 H)) a b =
        let l := totalEquiv T b
        match a with
        | Sum.inl x =>
            equivIntfChan 𝒦 𝒮 H
              (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) T.1
              (mkRowEquiv hvalid T x) l
        | Sum.inr f => if b = Sum.inr f then 1 else 0 := by
    intro T H a b
    cases a with
    | inl x =>
        rw [Matrix.map_apply]
        dsimp only [Mpoly]
        rw [Matrix.of_apply]
        dsimp only
        rw [MvPolynomial.eval_X, channelCoords_apply, equivIntfChan_apply',
          rxTruncMat_conjTranspose_mul]
    | inr f =>
        rw [Matrix.map_apply]
        dsimp only [Mpoly]
        rw [Matrix.of_apply]
        dsimp only
        by_cases hbf : b = Sum.inr f
        · simp only [hbf, ↓reduceIte, map_one]
        · simp only [hbf, ↓reduceIte, map_zero]
  have hwEval : ∀ (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (s : StreamIdx 𝒮) (l : Fin L),
      MvPolynomial.eval (channelCoords 𝒦 H) (wPoly s l) =
        ((Mpoly s.1).map (MvPolynomial.eval (channelCoords 𝒦 H))).cramer
          (rhsℂ s) ((totalEquiv s.1).symm l) := by
    intro H s l
    dsimp only [wPoly]
    rw [Matrix.cramer_apply]
    change (MvPolynomial.eval (channelCoords 𝒦 H) : MvPolynomial σ ℂ →+* ℂ)
      ((Mpoly s.1).updateCol ((totalEquiv s.1).symm l) (rhsPoly s)).det = _
    rw [RingHom.map_det, Matrix.cramer_apply]
    congr 1
    ext a b
    by_cases hb : b = (totalEquiv s.1).symm l
    · subst hb
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_self]
      by_cases hfa : a = Sum.inr (freeOfStream s)
      · subst hfa; simp only [rhsPoly, rhsℂ, Pi.single_eq_same, map_one]
      · simp only [rhsPoly, rhsℂ, Pi.single_eq_of_ne hfa, map_zero]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_ne hb]
  have hwNull : ∀ (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (s : StreamIdx 𝒮),
      (fun l ↦ MvPolynomial.eval (channelCoords 𝒦 H) (wPoly s l)) ∈
        LinearMap.ker (equivIntfChan 𝒦 𝒮 H
          (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) s.1.1).mulVecLin := by
    intro H s
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext r
    simp only [Pi.zero_apply]
    have hcr := Matrix.mulVec_cramer
      ((Mpoly s.1).map (MvPolynomial.eval (channelCoords 𝒦 H))) (rhsℂ s)
    have hrow := congrFun hcr (Sum.inl ((mkRowEquiv hvalid s.1).symm r))
    have hne_sr : (Sum.inl ((mkRowEquiv hvalid s.1).symm r) :
        (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
          FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr (freeOfStream s) := Sum.inl_ne_inr
    have hrhs0 : rhsℂ s (Sum.inl ((mkRowEquiv hvalid s.1).symm r)) = 0 := by
      dsimp only [rhsℂ]
      rw [Pi.single_eq_of_ne hne_sr]
    rw [Pi.smul_apply, smul_eq_mul, hrhs0, mul_zero] at hrow
    rw [← hrow]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (totalEquiv s.1)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hMpolyEval s.1 H (Sum.inl ((mkRowEquiv hvalid s.1).symm r)) b, hwEval H s]
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hDetM_H0 : ∀ T : ↥𝒮.toFinset,
      ((Mpoly T).map (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))).det ≠
        0 := by
    intro T
    let M0 := (Mpoly T).map (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))
    have hblock : M0 =
        Matrix.fromBlocks
          ((equivIntfChan 𝒦 𝒮 (chanH0 𝒦 𝒮 txEquiv Q₀)
            (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) T.1).submatrix
              (mkRowEquiv hvalid T) (mkColEmb hvalid txEquiv T (nonRepCol T)))
          (M0.submatrix Sum.inl Sum.inr)
          0
          (1 : Matrix (FreeCols hvalid txEquiv nonRepCol T)
            (FreeCols hvalid txEquiv nonRepCol T) ℂ) := by
      ext a b
      cases a with
      | inl x =>
          cases b with
          | inl y =>
              dsimp only [M0]
              rw [hMpolyEval T (chanH0 𝒦 𝒮 txEquiv Q₀)]
              have hcol : totalEquiv T (Sum.inl y) =
                  mkColEmb hvalid txEquiv T (nonRepCol T) y := rfl
              rw [hcol]
              rfl
          | inr f => rfl
      | inr f =>
          cases b with
          | inl y =>
              dsimp only [M0]
              rw [hMpolyEval T (chanH0 𝒦 𝒮 txEquiv Q₀)]
              have hne : (Sum.inl y : (NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
                  FreeCols hvalid txEquiv nonRepCol T) ≠ Sum.inr f := Sum.inl_ne_inr
              rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
              simp only [hne, ↓reduceIte]
          | inr g =>
              dsimp only [M0]
              rw [hMpolyEval T (chanH0 𝒦 𝒮 txEquiv Q₀)]
              rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
              by_cases hfg : g = f
              · subst hfg; simp only [↓reduceIte]
              · have hne : (Sum.inr g : (NonGroupStream 𝒮 T.1 ⊕ NonRepRow hvalid T) ⊕
                    FreeCols hvalid txEquiv nonRepCol T) ≠ Sum.inr f :=
                  fun h ↦ hfg (Sum.inr.inj h)
                simp only [hne, ↓reduceIte, Ne.symm hfg]
    exact det_ne_zero_of_fromBlocks M0 _ _ hblock (hQ₀ T)
  have hwH0 : ∀ s : StreamIdx 𝒮,
      (fun l ↦ MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)) (wPoly s l)) =
        fun l ↦
          if l = txEquiv (Sum.inl s) then
            ((Mpoly s.1).map
              (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))).det
          else 0 := by
    intro s
    let M0 := (Mpoly s.1).map (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))
    have heig : M0.mulVec (rhsℂ s) = rhsℂ s := by
      ext a
      have hsum_e : (∑ b : (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
            FreeCols hvalid txEquiv nonRepCol s.1, M0 a b * rhsℂ s b) =
          M0 a (Sum.inr (freeOfStream s)) := by
        dsimp only [rhsℂ]
        exact sum_mul_single_one (fun b ↦ M0 a b) (Sum.inr (freeOfStream s))
      change (∑ b : (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
          FreeCols hvalid txEquiv nonRepCol s.1, M0 a b * rhsℂ s b) = rhsℂ s a
      rw [hsum_e]
      have htot : totalEquiv s.1 (Sum.inr (freeOfStream s)) = txEquiv (Sum.inl s) := rfl
      cases a with
      | inl x =>
          dsimp only [M0]
          rw [hMpolyEval s.1 (chanH0 𝒦 𝒮 txEquiv Q₀)]
          change equivIntfChan 𝒦 𝒮 (chanH0 𝒦 𝒮 txEquiv Q₀)
              (fun u ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 u.1)) s.1.1
              (mkRowEquiv hvalid s.1 x) (totalEquiv s.1 (Sum.inr (freeOfStream s))) =
            rhsℂ s (Sum.inl x)
          rw [htot, equivIntfChan_apply', rxTrunc_mul_chanH0 𝒦 𝒮 hC2]
          simp only [streamA0Mat, Equiv.symm_apply_apply]
          have hmem : (mkRowEquiv hvalid s.1 x).1.1 ∉ s.1.1 :=
            (Finset.mem_sdiff.mp (mkRowEquiv hvalid s.1 x).1.2).2
          have hneS : s ≠
              (streamOfUserRow 𝒮 (mkRowEquiv hvalid s.1 x).1.1
                (mkRowEquiv hvalid s.1 x).2).1 := by
            intro heq
            have hmem2 := (streamOfUserRow 𝒮 (mkRowEquiv hvalid s.1 x).1.1
              (mkRowEquiv hvalid s.1 x).2).2
            rw [← heq] at hmem2
            exact hmem hmem2
          have hne_sr : (Sum.inl x :
              (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr (freeOfStream s) :=
            Sum.inl_ne_inr
          dsimp only [rhsℂ]
          rw [Pi.single_eq_of_ne hne_sr]
          simp only [hneS, ↓reduceIte]
      | inr f =>
          dsimp only [M0]
          rw [hMpolyEval s.1 (chanH0 𝒦 𝒮 txEquiv Q₀)]
          change (if Sum.inr (freeOfStream s) = (Sum.inr f :
                (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                  FreeCols hvalid txEquiv nonRepCol s.1) then (1 : ℂ) else 0) =
            rhsℂ s (Sum.inr f)
          by_cases hEq : f = freeOfStream s
          · subst hEq; simp only [↓reduceIte, rhsℂ, Pi.single_eq_same]
          · have hne1 : (Sum.inr (freeOfStream s) :
                (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                  FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr f :=
              fun h ↦ hEq (Sum.inr.inj h).symm
            have hne2 : (Sum.inr f :
                (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                  FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr (freeOfStream s) :=
              fun h ↦ hEq (Sum.inr.inj h)
            simp only [hne1, ↓reduceIte, rhsℂ, Pi.single_eq_of_ne hne2]
    have hcram : M0.cramer (rhsℂ s) = M0.det • rhsℂ s := by
      calc
        M0.cramer (rhsℂ s) = M0.cramer (M0.mulVec (rhsℂ s)) := by rw [heig]
        _ = M0.adjugate.mulVec (M0.mulVec (rhsℂ s)) :=
            Matrix.cramer_eq_adjugate_mulVec M0 (M0.mulVec (rhsℂ s))
        _ = (M0.adjugate * M0).mulVec (rhsℂ s) := Matrix.mulVec_mulVec _ _ _
        _ = (M0.det • (1 : Matrix
              ((NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                FreeCols hvalid txEquiv nonRepCol s.1)
              ((NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                FreeCols hvalid txEquiv nonRepCol s.1) ℂ)).mulVec (rhsℂ s) := by
            rw [Matrix.adjugate_mul]
        _ = M0.det • rhsℂ s := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext l
    rw [hwEval (chanH0 𝒦 𝒮 txEquiv Q₀) s l]
    change M0.cramer (rhsℂ s) ((totalEquiv s.1).symm l) = _
    rw [hcram, Pi.smul_apply, smul_eq_mul]
    have hl : (totalEquiv s.1).symm l = Sum.inr (freeOfStream s) ↔ l = txEquiv (Sum.inl s) := by
      rw [Equiv.symm_apply_eq]
      rfl
    cases hc : (totalEquiv s.1).symm l with
    | inl x =>
        have hne : l ≠ txEquiv (Sum.inl s) := fun h ↦ by
          have h' := hl.mpr h
          rw [hc] at h'
          cases h'
        have hne_sr : (Sum.inl x :
            (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
              FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr (freeOfStream s) :=
          Sum.inl_ne_inr
        dsimp only [rhsℂ]
        rw [Pi.single_eq_of_ne hne_sr, mul_zero]
        simp only [hne, ↓reduceIte]
    | inr f =>
        by_cases hEq : f = freeOfStream s
        · have hlEq : l = txEquiv (Sum.inl s) := hl.mp (by rw [hc, hEq])
          subst hEq
          simp only [rhsℂ, Pi.single_eq_same, mul_one, hlEq, ↓reduceIte]
          rfl
        · have hne : l ≠ txEquiv (Sum.inl s) := fun h ↦ by
            have h' := hl.mpr h
            rw [hc] at h'
            exact hEq (Sum.inr.inj h')
          have hne2 : (Sum.inr f :
              (NonGroupStream 𝒮 s.1.1 ⊕ NonRepRow hvalid s.1) ⊕
                FreeCols hvalid txEquiv nonRepCol s.1) ≠ Sum.inr (freeOfStream s) :=
            fun h ↦ hEq (Sum.inr.inj h)
          simp only [rhsℂ, Pi.single_eq_of_ne hne2, mul_zero, hne, ↓reduceIte]
  have heffEval : ∀ (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (k : ↥𝒦),
      (effPoly k).map (MvPolynomial.eval (channelCoords 𝒦 H)) =
        (rxTruncMat (G := G) (b := userStreamCount 𝒮 k.1))ᴴ * H k.1 *
          userPrecoderMat 𝒮
            (fun s l ↦ MvPolynomial.eval (channelCoords 𝒦 H) (wPoly s l)) k.1 := by
    intro H k
    ext i j
    rw [Matrix.map_apply]
    dsimp only [effPoly]
    rw [Matrix.of_apply, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_X, channelCoords_apply,
      rxTruncMat_conjTranspose_mul ((condC2_iff G 𝒦 𝒮).mp hC2 k.1 k.2), userPrecoderMat_apply]
  have hPne : P ≠ 0 := by
    intro hP0
    have hev := congrArg (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀))) hP0
    rw [map_zero] at hev
    have hev' : ∏ k : ↥𝒦,
        ((effPoly k).map
          (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))).det = 0 := by
      simpa only [P, MvPolynomial.eval_prod, RingHom.map_det, RingHom.mapMatrix_apply] using hev
    rw [Finset.prod_eq_zero_iff] at hev'
    obtain ⟨k, _, hk0⟩ := hev'
    have hdiag : (effPoly k).map
          (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀))) =
        Matrix.diagonal fun j ↦
          ((Mpoly (streamOfUserRow 𝒮 k.1 j).1.1).map
            (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))).det := by
      rw [heffEval]
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ l : Fin L,
          ((rxTruncMat (G := G) (b := userStreamCount 𝒮 k.1))ᴴ *
              chanH0 (G := G) 𝒦 𝒮 txEquiv Q₀ k.1) i l *
            userPrecoderMat 𝒮
              (fun s l ↦ MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀))
                (wPoly s l)) k.1 l j =
          if l = txEquiv (Sum.inl (streamOfUserRow 𝒮 k.1 j).1) then
            streamA0Mat 𝒦 𝒮 txEquiv k Q₀ i l *
              ((Mpoly (streamOfUserRow 𝒮 k.1 j).1.1).map
                (MvPolynomial.eval (channelCoords 𝒦 (chanH0 𝒦 𝒮 txEquiv Q₀)))).det
          else 0 := by
        intro l
        rw [rxTrunc_mul_chanH0 𝒦 𝒮 hC2, userPrecoderMat_apply, congrFun (hwH0 _) l]
        split_ifs <;> simp only [mul_zero]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, streamA0Mat, Equiv.symm_apply_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, one_mul]
      · have hneS : (streamOfUserRow 𝒮 k.1 j).1 ≠ (streamOfUserRow 𝒮 k.1 i).1 := fun h ↦
          hij ((streamOfUserRow 𝒮 k.1).injective (Subtype.ext h)).symm
        simp only [hneS, ↓reduceIte, zero_mul, hij]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hk0
    obtain ⟨j, _, hj0⟩ := hk0
    exact hDetM_H0 (streamOfUserRow 𝒮 k.1 j).1.1 hj0
  refine ⟨P, hPne, fun H hPH ↦ ?_⟩
  rw [isLinearlyDecodable_iff]
  refine ⟨fun k ↦ rxTruncMat (G := G) (b := userStreamCount 𝒮 k.1),
    fun s l ↦ MvPolynomial.eval (channelCoords 𝒦 H) (wPoly s l),
    fun s ↦ hwNull H s, fun k ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← heffEval H k,
    ← RingHom.mapMatrix_apply (MvPolynomial.eval (channelCoords 𝒦 H) : MvPolynomial σ ℂ →+* ℂ),
    ← RingHom.map_det]
  have hprod : ∏ u : ↥𝒦, MvPolynomial.eval (channelCoords 𝒦 H) (effPoly u).det ≠ 0 := by
    simpa only [P, MvPolynomial.eval_prod] using hPH
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k))

/-- Corollary of Lemma 1 (Eq. (5)): under `C₁` and `C₂`, the set of linearly decodable channel
coordinate vectors contains a nonempty Zariski-open dense subset of `(↥𝒦 × Fin G × Fin L) → ℂ`. -/
theorem linear_decodability_dense_zariski {K L G t : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hvalid : ValidGroupSet t 𝒦 𝒮)
    (hC1 : CondC1 L 𝒦 𝒮) (hC2 : CondC2 G 𝒦 𝒮) :
    ∃ U : Set (ChannelCoord L G 𝒦 → ℂ),
      @IsOpen (ChannelCoord L G 𝒦 → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord L G 𝒦)) U ∧
      @Dense (ChannelCoord L G 𝒦 → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord L G 𝒦)) U ∧
      ∀ h ∈ U, IsLinearlyDecodable L G 𝒦 𝒮 (channelOfCoords 𝒦 h) := by
  obtain ⟨P, hPne, hP⟩ := linear_decodability_exists_poly 𝒦 𝒮 hvalid hC1 hC2
  let U : Set (ChannelCoord L G 𝒦 → ℂ) := {h | MvPolynomial.eval h P ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [AlgebraicGeometry.isOpen_affineZariski_iff]
    refine ⟨Ideal.span {P}, ?_⟩
    ext h
    simp only [MvPolynomial.zeroLocus, Ideal.mem_span_singleton, MvPolynomial.aeval_def,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, U]
    exact ⟨fun hdiv ↦ hdiv P dvd_rfl, fun hP0 p ⟨q, hq⟩ ↦ by simp [hq, hP0]⟩
  · refine AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot ?_
    rw [eq_bot_iff]
    intro q hq
    have hvan : ∀ h, MvPolynomial.eval h (q * P) = 0 := by
      intro h
      by_cases hPh : MvPolynomial.eval h P = 0
      · simp [MvPolynomial.eval_mul, hPh]
      · have hq0 : MvPolynomial.eval h q = 0 := by
          simpa [MvPolynomial.vanishingIdeal, MvPolynomial.aeval_def] using hq h hPh
        simp [MvPolynomial.eval_mul, hq0]
    have hmul0 : q * P = 0 := MvPolynomial.funext hvan
    exact (mul_eq_zero.mp hmul0).resolve_right hPne
  · intro h hh
    refine hP (channelOfCoords 𝒦 h) ?_
    simpa [U, channelCoords_channelOfCoords] using hh

/-- Corollary of Lemma 1 (Eq. (5)): every subset of channel matrices with nonempty Euclidean
interior contains a linearly decodable channel realization whenever `C₁` and `C₂` hold. -/
theorem linear_decodability_of_nonempty_interior {K L G t : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hvalid : ValidGroupSet t 𝒦 𝒮)
    (hC1 : CondC1 L 𝒦 𝒮) (hC2 : CondC2 G 𝒦 𝒮)
    (S : Set (ChannelCoord L G 𝒦 → ℂ)) (hS : (interior S).Nonempty) :
    ∃ h ∈ S, IsLinearlyDecodable L G 𝒦 𝒮 (channelOfCoords 𝒦 h) := by
  obtain ⟨P, hPne, hP⟩ := linear_decodability_exists_poly 𝒦 𝒮 hvalid hC1 hC2
  by_contra hnone
  push Not at hnone
  have hvan : ∀ h ∈ S, MvPolynomial.eval h P = 0 := by
    intro h hh
    by_contra hne
    have hdec := hP (channelOfCoords 𝒦 h) (by simpa [channelCoords_channelOfCoords] using hne)
    exact hnone h hh hdec
  exact hPne (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hS hvan)

/-- Corollary of Lemma 1 (Eq. (5)): whenever `C₁` and `C₂` hold, there exists a complex MIMO
channel realization supporting linear zero-forcing decoding of `𝒮`. -/
theorem linear_decodability_exists_channel {K L G t : ℕ} (𝒦 : Finset (Fin K))
    (𝒮 : Multiset (Finset (Fin K))) (hvalid : ValidGroupSet t 𝒦 𝒮)
    (hC1 : CondC1 L 𝒦 𝒮) (hC2 : CondC2 G 𝒦 𝒮) :
    ∃ H : Fin K → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H := by
  obtain ⟨P, hPne, hP⟩ := linear_decodability_exists_poly 𝒦 𝒮 hvalid hC1 hC2
  have hex : ∃ h : ChannelCoord L G 𝒦 → ℂ, MvPolynomial.eval h P ≠ 0 := by
    by_contra hforall
    push Not at hforall
    exact hPne (MvPolynomial.funext hforall)
  obtain ⟨h, hh⟩ := hex
  exact ⟨channelOfCoords 𝒦 h,
    hP (channelOfCoords 𝒦 h) (by simpa [channelCoords_channelOfCoords] using hh)⟩

/-- Joint-hypothesis non-vacuity witness for Lemma 1 (Eq. (5)): for `K = 3` users, `L = 3` transmit
antennas, `G = 2` receive antennas, and cache-redundancy parameter `t = 1`, the 2-subset schedule
`𝒮 = {{0, 1}, {0, 2}, {1, 2}}` satisfies `ValidGroupSet`, `CondC1`, `CondC2`, and admits a linearly
decodable complex MIMO channel realization. -/
theorem lemma1_nonempty_witness :
    ∃ (K L G t : ℕ) (𝒦 : Finset (Fin K)) (𝒮 : Multiset (Finset (Fin K))),
      0 < K ∧ 0 < L ∧ 0 < G ∧ 0 < t ∧ 𝒦.Nonempty ∧ 𝒮 ≠ 0 ∧
      ValidGroupSet t 𝒦 𝒮 ∧ CondC1 L 𝒦 𝒮 ∧ CondC2 G 𝒦 𝒮 ∧
      (∃ H : Fin K → Matrix (Fin G) (Fin L) ℂ, IsLinearlyDecodable L G 𝒦 𝒮 H) := by
  let S : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  let 𝒦 : Finset (Fin 3) := Finset.univ
  let 𝒮 : Multiset (Finset (Fin 3)) := S.val
  have hvalid : ValidGroupSet 1 𝒦 𝒮 := by
    rw [validGroupSet_iff]
    intro T hT
    have hTS : T ∈ S := Finset.mem_val.mp hT
    have hcard : ∀ U ∈ S, U.card = 2 := by decide
    exact ⟨Finset.subset_univ T, hcard T hTS⟩
  have huser : ∀ k : Fin 3, userStreamCount 𝒮 k = 2 := by
    intro k
    rw [userStreamCount_def, ← Finset.filter_val, Finset.card_val]
    have hβ : ∀ u : Fin 3, (S.filter fun T ↦ u ∈ T).card = 2 := by decide
    exact hβ k
  have hC1 : CondC1 3 𝒦 𝒮 := by
    rw [condC1_iff]
    intro T hT
    have hTS : T ∈ S := Finset.mem_val.mp hT
    have hdiff : ∀ U ∈ S, (𝒦 \ U).card = 1 := by decide
    have hsum : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = 2 := by
      have hcongr : ∑ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = ∑ _k' ∈ 𝒦 \ T, 2 :=
        Finset.sum_congr rfl fun k' _ ↦ huser k'
      rw [hcongr, Finset.sum_const, smul_eq_mul, hdiff T hTS]
    have hmult : groupMultiplicity 𝒮 T ≤ 1 := by
      rw [groupMultiplicity_def]
      exact Multiset.nodup_iff_count_le_one.mp S.nodup T
    omega
  have hC2 : CondC2 2 𝒦 𝒮 := by
    rw [condC2_iff]
    intro k _
    exact (huser k).le
  refine ⟨3, 3, 2, 1, 𝒦, 𝒮, by omega, by omega, by omega, by omega, ⟨0, Finset.mem_univ 0⟩,
    ?_, hvalid, hC1, hC2, linear_decodability_exists_channel 𝒦 𝒮 hvalid hC1 hC2⟩
  intro h0
  have hmem : ({0, 1} : Finset (Fin 3)) ∈ 𝒮 := by
    rw [Finset.mem_val]
    simp [S]
  rw [h0] at hmem
  exact Multiset.notMem_zero _ hmem

end Papers.arxiv_2603_06534
