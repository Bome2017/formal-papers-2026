module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.ShuffleSound
import Mathlib.Tactic.Linarith

/-!
# Completeness of the 4-Bucket Shuffle Closure and Exact MSO Composition Theorems

This module completes the Shelah composition theorem for countable chains by proving the
completeness direction `shuffleStep_so_complete` of `shuffleBuckets` via the 4-bucket condensation
argument on `ℚ`, and combining all rank-induction steps into exact computable composition theorems
for `M.omegaPow`, `M.omegaStarPow`, and `Chain.shuffle`.

## Main results

- `Papers.arxiv_2605_18248.shuffleStep_so_complete`: completeness of `shuffleBuckets` at rank
  `r + 1` via 4-bucket condensation on `ℚ`.
- `Papers.arxiv_2605_18248.chainType_omegaPow`, `chainType_omegaStarPow`, `chainType_shuffle`:
  exact computable composition theorems at every quantifier rank `r` and arbitrary set arity `n`.
- `Papers.arxiv_2605_18248.chainSentType_omegaPow`, `chainSentType_omegaStarPow`,
  `chainSentType_shuffle`: sentence-type corollaries (`m = n = 0`).

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102 (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*, arXiv:2605.18248.
-/

public section

namespace Papers.arxiv_2605_18248

private theorem isConvex_inter_pred {α : Type*} [LinearOrder α] {J : Set α} (hConv : IsConvex J)
    {P : α → Prop} (hDown : ∀ x y : α, x ≤ y → P y → P x) :
    IsConvex { x ∈ J | P x } ∧ IsConvex { x ∈ J | ¬ P x } := by
  refine ⟨fun a b c ha hb hac hcb => ⟨hConv ha.1 hb.1 hac hcb, hDown c b hcb hb.2⟩,
    fun a b c ha hb hac hcb => ⟨hConv ha.1 hb.1 hac hcb, fun hc => ha.2 (hDown a c hac hc)⟩⟩

private theorem hasMinB_hasMaxB_split {J : Set ℚ} (hConv : IsConvex J)
    {P : ℚ → Prop} (hDown : ∀ x y : ℚ, x ≤ y → P y → P x)
    (h1 : { q ∈ J | P q }.Nonempty) (h2 : { q ∈ J | ¬ P q }.Nonempty) :
    hasMinB J = hasMinB { q ∈ J | P q } ∧
    hasMaxB J = hasMaxB { q ∈ J | ¬ P q } ∧
    !(hasMaxB { q ∈ J | P q } && hasMinB { q ∈ J | ¬ P q }) := by
  have hLt : ∀ x ∈ { q ∈ J | P q }, ∀ y ∈ { q ∈ J | ¬ P q }, x < y := by
    intro x hx y hy
    exact lt_of_not_ge fun hle => hy.2 (hDown y x hle hx.2)
  refine ⟨?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [hasMinB_eq_true_iff, hasMinB_eq_true_iff]
    constructor
    · rintro ⟨a, haJ, haMin⟩
      obtain ⟨b, hbJ, hPb⟩ := h1
      exact ⟨a, ⟨haJ, hDown a b (haMin b hbJ) hPb⟩, fun x hx => haMin x hx.1⟩
    · rintro ⟨a, ha1, haMin⟩
      refine ⟨a, ha1.1, fun x hxJ => ?_⟩
      by_cases hPx : P x
      · exact haMin x ⟨hxJ, hPx⟩
      · exact le_of_lt (hLt a ha1 x ⟨hxJ, hPx⟩)
  · apply Bool.eq_iff_iff.mpr
    rw [hasMaxB_eq_true_iff, hasMaxB_eq_true_iff]
    constructor
    · rintro ⟨b, hbJ, hbMax⟩
      obtain ⟨a, haJ, hnPa⟩ := h2
      refine ⟨b, ⟨hbJ, fun hPb => hnPa (hDown a b (hbMax a haJ) hPb)⟩, fun x hx => hbMax x hx.1⟩
    · rintro ⟨b, hb2, hbMax⟩
      refine ⟨b, hb2.1, fun x hxJ => ?_⟩
      by_cases hPx : P x
      · exact le_of_lt (hLt x ⟨hxJ, hPx⟩ b hb2)
      · exact hbMax x ⟨hxJ, hPx⟩
  · cases hMax : hasMaxB { q ∈ J | P q } <;> cases hMin : hasMinB { q ∈ J | ¬ P q } <;>
      simp only [Bool.and_false, Bool.and_true, Bool.not_false]
    obtain ⟨a, ha1, haMax⟩ := hasMaxB_eq_true_iff.mp hMax
    obtain ⟨b, hb2, hbMin⟩ := hasMinB_eq_true_iff.mp hMin
    have hab : a < b := hLt a ha1 b hb2
    let c : ℚ := (a + b) / 2
    have hac : a < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    have hcJ : c ∈ J := hConv ha1.1 hb2.1 (le_of_lt hac) (le_of_lt hcb)
    by_cases hPc : P c
    · exact absurd (haMax c ⟨hcJ, hPc⟩) (not_le.mpr hac)
    · exact absurd (hbMin c ⟨hcJ, hPc⟩) (not_le.mpr hcb)

/-! ### Private 4-Bucket Condensation Context on `ℚ` -/

private structure ShCtx (k r m n : ℕ) where
  hm : 0 < m
  F : Fin m → Chain.{0} k
  VF : ∀ j : Fin m, Fin n → Set (F j).carrier
  T : Set (Chain.shuffle hm F).carrier

private noncomputable abbrev ShCtx.S {k r m n : ℕ} (C : ShCtx k r m n) :
    Finset (MSOType k (r + 1) 0 n) :=
  Finset.univ.image fun j : Fin m => chainType (r + 1) (C.F j) Fin.elim0 (C.VF j)

private noncomputable abbrev ShCtx.U {k r m n : ℕ} (C : ShCtx k r m n) :
    Finset (MSOType k r 0 (n + 1)) :=
  C.S.biUnion fun s => s.2.2

private noncomputable abbrev ShCtx.B {k r m n : ℕ} (C : ShCtx k r m n) :
    Bucket4 (MSOType k r 0 (n + 1)) :=
  shuffleBuckets (rankOps k r) C.S

private noncomputable abbrev ShCtx.Btilde {k r m n : ℕ} (C : ShCtx k r m n) :
    Bucket4 (MSOType k r 0 (n + 1)) :=
  addSingletons4 C.U C.B

private abbrev ShCtx.Vfull {k r m n : ℕ} (C : ShCtx k r m n) :
    Fin (n + 1) → Set (Chain.sigmaSum (fun q : ℚ => C.F (denseRatColor C.hm q))).carrier :=
  Fin.snoc (liftSetsShuffle C.hm C.F C.VF) C.T

private abbrev ShCtx.subChain {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) : Chain.{0} k :=
  Chain.sigmaSum (fun q : J => C.F (denseRatColor C.hm q.1))

private abbrev ShCtx.subSets {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) :
    Fin (n + 1) → Set (C.subChain J).carrier :=
  fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ :
    Σ q : ℚ, (C.F (denseRatColor C.hm q)).carrier) ∈ C.Vfull j }

private noncomputable def ShCtx.subType {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) :
    MSOType k r 0 (n + 1) :=
  chainType r (C.subChain J) Fin.elim0 (C.subSets J)

private def ShCtx.InB {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) : Prop :=
  C.subType J ∈ C.B (hasMinB J, hasMaxB J)

private def ShCtx.InBtilde {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) : Prop :=
  C.subType J ∈ C.Btilde (hasMinB J, hasMaxB J)

private def ShCtx.Rel {k r m n : ℕ} (C : ShCtx k r m n) (q₁ q₂ : ℚ) : Prop :=
  ∀ J : Set ℚ, J.Nonempty → IsConvex J → J ⊆ Set.Icc (min q₁ q₂) (max q₁ q₂) → C.InBtilde J

private theorem ShCtx.inB_to_inBtilde {k r m n : ℕ} {C : ShCtx k r m n} {J : Set ℚ}
    (h : C.InB J) : C.InBtilde J :=
  mem_addSingletons4.mpr (Or.inr h)

private theorem ShCtx.singMem {k r m n : ℕ} (C : ShCtx k r m n) (q : ℚ) :
    C.subType {q} ∈
      (chainType (r + 1) (C.F (denseRatColor C.hm q)) Fin.elim0
        (C.VF (denseRatColor C.hm q))).2.2 := by
  rw [mem_chainType_soSet]
  refine ⟨{ a | toLex (⟨q, a⟩ : Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.T }, ?_⟩
  symm
  refine (chainType_sigmaSum_unique (r := r) (i₀ := (⟨q, rfl⟩ : ({q} : Set ℚ)))
    (fun ⟨x, hx⟩ => Subtype.ext hx) (fun x : ({q} : Set ℚ) => C.F (denseRatColor C.hm x.1))
    (C.subSets {q})).trans ?_
  congr 1
  funext j
  refine Fin.lastCases ?_ ?_ j
  · ext a
    refine (mem_snoc_last (liftSetsShuffle C.hm C.F C.VF) C.T _).trans ?_
    refine Iff.trans Iff.rfl
      (mem_snoc_last (C.VF (denseRatColor C.hm q))
        { a' | toLex (⟨q, a'⟩ : Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.T } a).symm
  · intro j₀; ext a
    exact (mem_snoc_castSucc (liftSetsShuffle C.hm C.F C.VF) C.T j₀ _).trans
      (mem_snoc_castSucc (C.VF (denseRatColor C.hm q)) _ j₀ a).symm

private theorem ShCtx.singInBtilde {k r m n : ℕ} (C : ShCtx k r m n) (q : ℚ) :
    C.InBtilde {q} := by
  have hMin : hasMinB ({q} : Set ℚ) = true :=
    hasMinB_eq_true_iff.mpr ⟨q, rfl, fun x hx => le_of_eq hx.symm⟩
  have hMax : hasMaxB ({q} : Set ℚ) = true :=
    hasMaxB_eq_true_iff.mpr ⟨q, rfl, fun x hx => le_of_eq hx⟩
  change C.subType {q} ∈ C.Btilde (hasMinB {q}, hasMaxB {q})
  rw [hMin, hMax]
  exact mem_addSingletons4.mpr (Or.inl ⟨rfl, rfl,
    Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨denseRatColor C.hm q, Finset.mem_univ _, rfl⟩,
      C.singMem q⟩⟩)

private theorem ShCtx.subSplit {k r m n : ℕ} (C : ShCtx k r m n) (J : Set ℚ) (P : ℚ → Prop)
    (hDown : ∀ x y : ℚ, x ≤ y → P y → P x) :
    C.subType J = addType (C.subType { q ∈ J | P q }) (C.subType { q ∈ J | ¬ P q }) := by
  have h1 := chainType_sigmaSum_splitPred (r := r) (fun q : J => C.F (denseRatColor C.hm q.1))
    (C.subSets J) (fun q : J => P q.1) (fun x y hxy hy => hDown x.1 y.1 hxy hy)
  let eL : { q ∈ J | P q } ≃o { q : J // P q.1 } :=
    orderIsoOfStrictMonoSurj (fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (fun _ _ h => h)
      (fun ⟨⟨q, hqJ⟩, hPq⟩ => ⟨⟨q, hqJ, hPq⟩, rfl⟩)
  let eR : { q ∈ J | ¬ P q } ≃o { q : J // ¬ P q.1 } :=
    orderIsoOfStrictMonoSurj (fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (fun _ _ h => h)
      (fun ⟨⟨q, hqJ⟩, hPq⟩ => ⟨⟨q, hqJ, hPq⟩, rfl⟩)
  have hL := chainType_sigmaSum_reindex (r := r) eL
    (fun x : { q : J // P q.1 } => C.F (denseRatColor C.hm x.1.1))
    (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ :
      Σ q : J, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets J j })
  have hR := chainType_sigmaSum_reindex (r := r) eR
    (fun x : { q : J // ¬ P q.1 } => C.F (denseRatColor C.hm x.1.1))
    (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ :
      Σ q : J, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets J j })
  exact h1.trans (congrArg₂ addType hL hR)

private theorem ShCtx.splitInB {k r m n : ℕ} (C : ShCtx k r m n) {J : Set ℚ} (hConv : IsConvex J)
    {P : ℚ → Prop} (hDown : ∀ x y : ℚ, x ≤ y → P y → P x)
    (h1 : { q ∈ J | P q }.Nonempty) (h2 : { q ∈ J | ¬ P q }.Nonempty)
    (hB1 : C.InBtilde { q ∈ J | P q }) (hB2 : C.InBtilde { q ∈ J | ¬ P q }) : C.InB J := by
  obtain ⟨hMinEq, hMaxEq, hMid⟩ := hasMinB_hasMaxB_split hConv hDown h1 h2
  change C.subType J ∈ C.B (hasMinB J, hasMaxB J)
  rw [C.subSplit J P hDown, hMinEq, hMaxEq]
  exact shuffleBuckets_add_mem (rankOps k r) C.S hMid hB1 hB2

private theorem ShCtx.relRefl {k r m n : ℕ} (C : ShCtx k r m n) (q : ℚ) : C.Rel q q := by
  intro J hJne _ hJsub
  have hEq : J = {q} := by
    ext x; constructor
    · intro hx
      have hIcc := hJsub hx
      rw [min_self, max_self, Set.mem_Icc] at hIcc
      exact le_antisymm hIcc.2 hIcc.1
    · rintro rfl
      obtain ⟨y, hy⟩ := hJne
      have hIcc := hJsub hy
      rw [min_self, max_self, Set.mem_Icc] at hIcc
      have hyx : y = x := le_antisymm hIcc.2 hIcc.1
      exact hyx ▸ hy
  rw [hEq]
  exact C.singInBtilde q

private theorem ShCtx.relSymm {k r m n : ℕ} {C : ShCtx k r m n} {q₁ q₂ : ℚ}
    (h : C.Rel q₁ q₂) : C.Rel q₂ q₁ := by
  intro J hne hconv hsub
  rw [min_comm, max_comm] at hsub
  exact h J hne hconv hsub

private theorem ShCtx.relTransLe {k r m n : ℕ} {C : ShCtx k r m n} {q₁ q₂ q₃ : ℚ}
    (h13 : q₁ ≤ q₃) (h12 : C.Rel q₁ q₂) (h23 : C.Rel q₂ q₃) : C.Rel q₁ q₃ := by
  intro J hne hconv hsub
  rw [min_eq_left h13, max_eq_right h13] at hsub
  by_cases h21 : q₂ ≤ q₁
  · refine h23 J hne hconv (Set.Subset.trans hsub ?_)
    rw [min_eq_left (le_trans h21 h13), max_eq_right (le_trans h21 h13)]
    exact Set.Icc_subset_Icc_left h21
  · by_cases h32 : q₃ ≤ q₂
    · refine h12 J hne hconv (Set.Subset.trans hsub ?_)
      rw [min_eq_left (le_trans h13 h32), max_eq_right (le_trans h13 h32)]
      exact Set.Icc_subset_Icc_right h32
    · have h12lt : q₁ < q₂ := lt_of_not_ge h21
      have h23lt : q₂ < q₃ := lt_of_not_ge h32
      have hDown : ∀ x y : ℚ, x ≤ y → y < q₂ → x < q₂ := fun _ _ hxy hy => lt_of_le_of_lt hxy hy
      obtain ⟨hConv1, hConv2⟩ := isConvex_inter_pred hconv hDown
      have hSub1 : { q ∈ J | q < q₂ } ⊆ Set.Icc (min q₁ q₂) (max q₁ q₂) := by
        intro x hx
        rw [min_eq_left (le_of_lt h12lt), max_eq_right (le_of_lt h12lt)]
        exact ⟨(hsub hx.1).1, le_of_lt hx.2⟩
      have hSub2 : { q ∈ J | ¬ q < q₂ } ⊆ Set.Icc (min q₂ q₃) (max q₂ q₃) := by
        intro x hx
        rw [min_eq_left (le_of_lt h23lt), max_eq_right (le_of_lt h23lt)]
        exact ⟨not_lt.mp hx.2, (hsub hx.1).2⟩
      by_cases h1ne : { q ∈ J | q < q₂ }.Nonempty
      · by_cases h2ne : { q ∈ J | ¬ q < q₂ }.Nonempty
        · exact C.inB_to_inBtilde (C.splitInB hconv hDown h1ne h2ne
            (h12 _ h1ne hConv1 hSub1) (h23 _ h2ne hConv2 hSub2))
        · have hEq : J = { q ∈ J | q < q₂ } := by
            ext x; constructor
            · intro hx; by_contra hn; exact h2ne ⟨x, hx, fun hlt => hn ⟨hx, hlt⟩⟩
            · exact fun hx => hx.1
          rw [hEq]; exact h12 _ h1ne hConv1 hSub1
      · have hEq : J = { q ∈ J | ¬ q < q₂ } := by
          ext x; constructor
          · intro hx; exact ⟨hx, fun hlt => h1ne ⟨x, hx, hlt⟩⟩
          · exact fun hx => hx.1
        rw [hEq]; exact h23 _ (hEq ▸ hne) hConv2 hSub2

private theorem ShCtx.relTrans {k r m n : ℕ} {C : ShCtx k r m n} {q₁ q₂ q₃ : ℚ}
    (h12 : C.Rel q₁ q₂) (h23 : C.Rel q₂ q₃) : C.Rel q₁ q₃ := by
  rcases le_total q₁ q₃ with h13 | h31
  · exact C.relTransLe h13 h12 h23
  · exact C.relSymm (C.relTransLe h31 (C.relSymm h23) (C.relSymm h12))

private theorem ShCtx.relConvex {k r m n : ℕ} {C : ShCtx k r m n} {a b c : ℚ}
    (hab : C.Rel a b) (hac : a ≤ c) (hcb : c ≤ b) : C.Rel a c := by
  intro J hne hconv hsub
  have hab' : a ≤ b := le_trans hac hcb
  refine hab J hne hconv (Set.Subset.trans hsub ?_)
  rw [min_eq_left hac, max_eq_right hac, min_eq_left hab', max_eq_right hab']
  exact Set.Icc_subset_Icc_right hcb

private theorem ShCtx.notRelLt {k r m n : ℕ} {C : ShCtx k r m n} {a b a' b' : ℚ}
    (hnab : ¬ C.Rel a b) (hab : a < b) (haa' : C.Rel a a') (hbb' : C.Rel b b') : a' < b' := by
  by_contra hge
  have hba' : b' ≤ a' := not_lt.mp hge
  rcases le_or_gt a b' with hab' | hb'a
  · rcases le_or_gt b' b with _ | hbb'lt
    · exact hnab (C.relTrans (C.relConvex haa' hab' hba') (C.relSymm hbb'))
    · exact hnab (C.relConvex haa' (le_of_lt hab) (le_trans (le_of_lt hbb'lt) hba'))
  · exact hnab (C.relTrans
      (C.relSymm (C.relConvex (C.relSymm hbb') (le_of_lt hb'a) (le_of_lt hab))) (C.relSymm hbb'))

private def ShCtx.setoid {k r m n : ℕ} (C : ShCtx k r m n) : Setoid ℚ :=
  ⟨C.Rel, ⟨C.relRefl, C.relSymm, C.relTrans⟩⟩

private abbrev ShCtx.Q {k r m n : ℕ} (C : ShCtx k r m n) : Type := Quotient C.setoid

private def ShCtx.mkQ {k r m n : ℕ} (C : ShCtx k r m n) : ℚ → C.Q := Quotient.mk C.setoid

@[instance_reducible]
private noncomputable def ShCtx.linearOrderQ {k r m n : ℕ} (C : ShCtx k r m n) :
    LinearOrder C.Q := by
  classical
  let leQ : C.Q → C.Q → Prop :=
    Quotient.lift₂ (fun a b => C.Rel a b ∨ a ≤ b) fun a₁ b₁ a₂ b₂ ha hb => by
      apply propext; constructor
      · rintro (hr | hle)
        · exact Or.inl (C.relTrans (C.relSymm ha) (C.relTrans hr hb))
        · by_cases hr : C.Rel a₁ b₁
          · exact Or.inl (C.relTrans (C.relSymm ha) (C.relTrans hr hb))
          · have hlt : a₁ < b₁ := lt_of_le_of_ne hle (fun hEq => hr (hEq ▸ C.relRefl a₁))
            exact Or.inr (le_of_lt (C.notRelLt hr hlt ha hb))
      · rintro (hr | hle)
        · exact Or.inl (C.relTrans ha (C.relTrans hr (C.relSymm hb)))
        · by_cases hr : C.Rel a₂ b₂
          · exact Or.inl (C.relTrans ha (C.relTrans hr (C.relSymm hb)))
          · have hlt : a₂ < b₂ := lt_of_le_of_ne hle (fun hEq => hr (hEq ▸ C.relRefl a₂))
            exact Or.inr (le_of_lt (C.notRelLt hr hlt (C.relSymm ha) (C.relSymm hb)))
  exact
    { le := leQ
      le_refl := fun E => Quotient.inductionOn E fun a => Or.inl (C.relRefl a)
      le_trans := fun E₁ E₂ E₃ => Quotient.inductionOn₃ E₁ E₂ E₃ fun a b c hab hbc => by
        rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
        · exact Or.inl (C.relTrans h1 h2)
        · by_cases hbc' : C.Rel b c
          · exact Or.inl (C.relTrans h1 hbc')
          · have hlt : b < c := lt_of_le_of_ne h2 (fun hEq => hbc' (hEq ▸ C.relRefl b))
            exact Or.inr (le_of_lt (C.notRelLt hbc' hlt (C.relSymm h1) (C.relRefl c)))
        · by_cases hab' : C.Rel a b
          · exact Or.inl (C.relTrans hab' h2)
          · have hlt : a < b := lt_of_le_of_ne h1 (fun hEq => hab' (hEq ▸ C.relRefl a))
            exact Or.inr (le_of_lt (C.notRelLt hab' hlt (C.relRefl a) h2))
        · exact Or.inr (le_trans h1 h2)
      le_antisymm := fun E₁ E₂ => Quotient.inductionOn₂ E₁ E₂ fun a b hab hba => by
        apply Quotient.sound
        rcases hab with h1 | h1
        · exact h1
        · rcases hba with h2 | h2
          · exact C.relSymm h2
          · exact (le_antisymm h1 h2) ▸ C.relRefl a
      le_total := fun E₁ E₂ => Quotient.inductionOn₂ E₁ E₂ fun a b => by
        rcases le_total a b with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      toDecidableLE := Classical.decRel _ }

private theorem ShCtx.mkQ_mono {k r m n : ℕ} (C : ShCtx k r m n) {a b : ℚ} (hab : a ≤ b) :
    @LE.le C.Q C.linearOrderQ.toLE (C.mkQ a) (C.mkQ b) :=
  Or.inr hab

private theorem ShCtx.mkQ_eq_iff {k r m n : ℕ} (C : ShCtx k r m n) {a b : ℚ} :
    C.mkQ a = C.mkQ b ↔ C.Rel a b :=
  Quotient.eq'

private theorem ShCtx.mkQ_lt_iff {k r m n : ℕ} (C : ShCtx k r m n) {a b : ℚ} :
    @LT.lt C.Q C.linearOrderQ.toLT (C.mkQ a) (C.mkQ b) ↔ ¬ C.Rel a b ∧ a < b := by
  let _ : LinearOrder C.Q := C.linearOrderQ
  rw [lt_iff_le_not_ge]
  change (C.Rel a b ∨ a ≤ b) ∧ ¬ (C.Rel b a ∨ b ≤ a) ↔ ¬ C.Rel a b ∧ a < b
  constructor
  · rintro ⟨_, h2⟩
    exact ⟨fun hr => h2 (Or.inl (C.relSymm hr)), lt_of_not_ge fun hba => h2 (Or.inr hba)⟩
  · rintro ⟨hnb, hlt⟩
    exact ⟨Or.inr (le_of_lt hlt), fun h => h.elim (fun hr => hnb (C.relSymm hr)) (not_le.mpr hlt)⟩

/-! ### Single-Class Condensation Lemmas -/

private theorem shRamseySeg {k r m n : ℕ} (C : ShCtx k r m n) (seg : ℕ → ℕ → Set ℚ)
    (dflt : MSOType k r 0 (n + 1)) :
    ∃ (col : MSOType k r 0 (n + 1)) (g : ℕ → ℕ),
      StrictMono g ∧ ∀ i j : ℕ, i < j → C.subType (seg (g i) (g j)) = col := by
  let cFn : ℕ → ℕ → MSOType k r 0 (n + 1) := fun i j =>
    if i < j then C.subType (seg i j) else dflt
  obtain ⟨col, g, hgMono, hgCol⟩ := ramsey_pairs cFn
  refine ⟨col, g, hgMono, fun i j hij => ?_⟩
  have hlt : g i < g j := hgMono hij
  simpa [cFn, hlt] using hgCol i j hij

private theorem sigmaLex_subtype_strictMono {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    {K : Set α} {S : ι → Set α} (f : (Σₗ i : ι, S i) → K)
    (hVal : ∀ z, (f z).1 = (ofLex z).2.1)
    (hCross : ∀ {i₁ i₂ : ι} {q₁ : S i₁} {q₂ : S i₂}, i₁ < i₂ → q₁.1 < q₂.1) :
    StrictMono f := by
  intro x y hxy
  obtain ⟨⟨p₁, q₁⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨p₂, q₂⟩, rfl⟩ := toLex.surjective y
  apply Subtype.mk_lt_mk.mpr
  rw [hVal, hVal]
  rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
  · exact hCross hlt
  · subst heq; exact hlt

private theorem ShCtx.singleClass_tf {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    {K : Set ℚ} (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    (hMin : hasMinB K = true) (hMax : hasMaxB K = false) : C.InB K := by
  classical
  have _ : Countable ℚ := countable_rat
  obtain ⟨a, haK, haMin⟩ := hasMinB_eq_true_iff.mp hMin
  have hNoMax : ∀ x : K, ∃ y : K, x < y := by
    intro ⟨x, hxK⟩
    by_contra hall
    push Not at hall
    have hMaxTrue : hasMaxB K = true :=
      hasMaxB_eq_true_iff.mpr ⟨x, hxK, fun y hy => hall ⟨y, hy⟩⟩
    rw [hMax] at hMaxTrue; cases hMaxTrue
  obtain ⟨f, _, hfMono, hfCof⟩ := exists_strictMono_cofinal (⟨a, haK⟩ : K) hNoMax
  let seg : ℕ → ℕ → Set ℚ := fun i j => { q : ℚ | (f i).1 ≤ q ∧ q < (f j).1 }
  have hSegIn : ∀ {i j : ℕ}, i < j → C.subType (seg i j) ∈ C.Btilde (true, false) := by
    intro i j hij
    have hlt : (f i).1 < (f j).1 := hfMono hij
    have hSegConv : IsConvex (seg i j) := fun x y z hx hy hxz hzy =>
      ⟨le_trans hx.1 hxz, lt_of_le_of_lt hzy hy.2⟩
    have hSegNe : (seg i j).Nonempty := ⟨(f i).1, le_refl _, hlt⟩
    have hSegMin : hasMinB (seg i j) = true :=
      hasMinB_eq_true_iff.mpr ⟨(f i).1, ⟨le_refl _, hlt⟩, fun x hx => hx.1⟩
    have hSegMax : hasMaxB (seg i j) = false := by
      cases h : hasMaxB (seg i j)
      · rfl
      · obtain ⟨b, hb, hbMax⟩ := hasMaxB_eq_true_iff.mp h
        let c : ℚ := (b + (f j).1) / 2
        have hbc : b < c := by dsimp only [c]; linarith [hb.2]
        have hcj : c < (f j).1 := by dsimp only [c]; linarith [hb.2]
        exact absurd (hbMax c ⟨le_trans hb.1 (le_of_lt hbc), hcj⟩) (not_le.mpr hbc)
    have hIcc : seg i j ⊆ Set.Icc (min (f i).1 (f j).1) (max (f i).1 (f j).1) := by
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact fun q hq => ⟨hq.1, le_of_lt hq.2⟩
    have hB := hSame (f i).1 (f i).2 (f j).1 (f j).2 (seg i j) hSegNe hSegConv hIcc
    change C.subType (seg i j) ∈ C.Btilde (hasMinB (seg i j), hasMaxB (seg i j)) at hB
    rwa [hSegMin, hSegMax] at hB
  obtain ⟨col, g, hgMono, hColEq⟩ := shRamseySeg C seg (C.subType {a})
  have hColMem : col ∈ C.Btilde (true, false) := by
    rw [← hColEq 0 1 Nat.zero_lt_one]
    exact hSegIn (hgMono Nat.zero_lt_one)
  let Ktail : Set ℚ := { q ∈ K | (f (g 0)).1 ≤ q }
  have hTailCof : ∀ q ∈ Ktail, ∃ p : ℕ, q < (f (g (p + 1))).1 := by
    intro q hq
    obtain ⟨m₀, hm₀⟩ := hfCof ⟨q, hq.1⟩
    refine ⟨m₀, lt_of_lt_of_le hm₀ ?_⟩
    exact hfMono.monotone (le_trans (hgMono.id_le m₀) (le_of_lt (hgMono (Nat.lt_succ_self m₀))))
  let eTail : (Σₗ p : ℕ, seg (g p) (g (p + 1))) ≃o Ktail :=
    orderIsoOfStrictMonoSurj
      (fun x => ⟨(ofLex x).2.1,
        hConv (f (g (ofLex x).1)).2 (f (g ((ofLex x).1 + 1))).2
          (ofLex x).2.2.1 (le_of_lt (ofLex x).2.2.2),
        le_trans (hfMono.monotone (hgMono.monotone (Nat.zero_le _))) (ofLex x).2.2.1⟩)
      (sigmaLex_subtype_strictMono _ (fun _ => rfl) fun {p₁ p₂} {q₁ q₂} hlt =>
        lt_of_lt_of_le q₁.2.2 (le_trans
          (hfMono.monotone (hgMono.monotone (Nat.succ_le_of_lt hlt))) q₂.2.1))
      (by
        intro ⟨q, hqK, hqGe⟩
        have hEx := hTailCof q ⟨hqK, hqGe⟩
        let p := Nat.find hEx
        have hpLt : q < (f (g (p + 1))).1 := Nat.find_spec hEx
        have hpGe : (f (g p)).1 ≤ q := by
          cases hp : p with
          | zero => exact hqGe
          | succ p' =>
            have hNot : ¬ q < (f (g (p' + 1))).1 := Nat.find_min hEx (by omega)
            exact not_lt.mp hNot
        exact ⟨toLex ⟨p, ⟨q, hpGe, hpLt⟩⟩, Subtype.ext rfl⟩)
  let I₀ := seg (g 0) (g 1)
  let B₀ := C.subChain I₀
  let VB₀ := C.subSets I₀
  have hTailEq : C.subType Ktail = omegaType col := by
    have h1 := chainType_sigmaSum_reindex (r := r) eTail
      (fun q : Ktail => C.F (denseRatColor C.hm q.1)) (C.subSets Ktail)
    have h2 := chainType_sigmaSum_sigma (r := r)
      (fun x : Σₗ p : ℕ, seg (g p) (g (p + 1)) => C.F (denseRatColor C.hm (ofLex x).2.1))
      (fun j => { p | toLex (⟨eTail (ofLex p).1, (ofLex p).2⟩ :
        Σ q : Ktail, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets Ktail j })
    have h3 :
        chainType r (Chain.sigmaSum fun p : ℕ => C.subChain (seg (g p) (g (p + 1)))) Fin.elim0
          (fun j => { p | toLex (⟨(ofLex (ofLex p).2).1.1, (ofLex (ofLex p).2).2⟩ :
            Σ q : ℚ, (C.F (denseRatColor C.hm q)).carrier) ∈ C.Vfull j }) =
        chainType r B₀.omegaPow Fin.elim0 (liftSetsOmega B₀ VB₀) := by
      apply chainType_sigmaSum_congr
      intro p
      have hpEq : C.subType (seg (g p) (g (p + 1))) = col := hColEq p (p + 1) (Nat.lt_succ_self p)
      have h0Eq : C.subType I₀ = col := hColEq 0 1 Nat.zero_lt_one
      have hL :
          chainType r (C.subChain (seg (g p) (g (p + 1)))) Fin.elim0
            (sigmaLiftSets (fun c : ℕ => C.subChain (seg (g c) (g (c + 1))))
              (fun j => { q | toLex (⟨(ofLex (ofLex q).2).1.1, (ofLex (ofLex q).2).2⟩ :
                Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.Vfull j }) p) =
          C.subType (seg (g p) (g (p + 1))) := by
        congr 1; funext j; ext q; rw [mem_sigmaLiftSets]; rfl
      have hR :
          chainType r B₀ Fin.elim0 (sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p) =
          C.subType I₀ := by
        congr 1; funext j; ext q
        exact (mem_sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p j q).trans Iff.rfl
      exact hL.trans (hpEq.trans (h0Eq.symm.trans hR.symm))
    exact h1.trans (h2.trans (h3.trans ((ihOmega B₀ VB₀).trans
      (congrArg omegaType (hColEq 0 1 Nat.zero_lt_one)))))
  have hTailMin : hasMinB Ktail = true :=
    hasMinB_eq_true_iff.mpr ⟨(f (g 0)).1, ⟨(f (g 0)).2, le_refl _⟩, fun x hx => hx.2⟩
  have hTailMax : hasMaxB Ktail = false := by
    cases h : hasMaxB Ktail
    · rfl
    · obtain ⟨b, hb, hbMax⟩ := hasMaxB_eq_true_iff.mp h
      obtain ⟨y, hy⟩ := hNoMax ⟨b, hb.1⟩
      exact absurd (hbMax y.1 ⟨y.2, le_trans hb.2 (le_of_lt hy)⟩) (not_le.mpr hy)
  have hTailInB : C.InB Ktail := by
    change C.subType Ktail ∈ C.B (hasMinB Ktail, hasMaxB Ktail)
    rw [hTailEq, hTailMin, hTailMax]
    simpa [ShCtx.B] using shuffleBuckets_omega_mem (rankOps k r) C.S (l := true) (r1 := false)
      (by decide) hColMem
  let P : ℚ → Prop := fun q => q < (f (g 0)).1
  have hDown : ∀ x y : ℚ, x ≤ y → P y → P x := fun _ _ hxy hy => lt_of_le_of_lt hxy hy
  have hEqTail : { q ∈ K | ¬ P q } = Ktail := by ext q; simp [P, Ktail, not_lt]
  by_cases hPreNe : { q ∈ K | P q }.Nonempty
  · have hPreConv := (isConvex_inter_pred hConv hDown).1
    have hPreSub : { q ∈ K | P q } ⊆ Set.Icc (min a (f (g 0)).1) (max a (f (g 0)).1) := by
      have haLe : a ≤ (f (g 0)).1 := haMin (f (g 0)).1 (f (g 0)).2
      rw [min_eq_left haLe, max_eq_right haLe]
      exact fun q hq => ⟨haMin q hq.1, le_of_lt hq.2⟩
    have hPreInB : C.InBtilde { q ∈ K | P q } :=
      hSame a haK (f (g 0)).1 (f (g 0)).2 _ hPreNe hPreConv hPreSub
    have hTailNe : { q ∈ K | ¬ P q }.Nonempty := by
      rw [hEqTail]; exact ⟨(f (g 0)).1, (f (g 0)).2, le_refl _⟩
    exact C.splitInB hConv hDown hPreNe hTailNe hPreInB (hEqTail ▸ C.inB_to_inBtilde hTailInB)
  · have hEqK : K = Ktail := by
      ext q; constructor
      · intro hqK; exact ⟨hqK, not_lt.mp fun hlt => hPreNe ⟨q, hqK, hlt⟩⟩
      · exact fun hq => hq.1
    rwa [hEqK]

private theorem ShCtx.singleClass_ft {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    {K : Set ℚ} (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    (hMin : hasMinB K = false) (hMax : hasMaxB K = true) : C.InB K := by
  classical
  have _ : Countable ℚ := countable_rat
  obtain ⟨b, hbK, hbMax⟩ := hasMaxB_eq_true_iff.mp hMax
  have hNoMin : ∀ x : K, ∃ y : K, y < x := by
    intro ⟨x, hxK⟩
    by_contra hall
    push Not at hall
    have hMinTrue : hasMinB K = true :=
      hasMinB_eq_true_iff.mpr ⟨x, hxK, fun y hy => hall ⟨y, hy⟩⟩
    rw [hMin] at hMinTrue; cases hMinTrue
  obtain ⟨f, _, hfAnti, hfCoi⟩ := exists_strictAnti_coinitial (⟨b, hbK⟩ : K) hNoMin
  let seg : ℕ → ℕ → Set ℚ := fun i j => { q : ℚ | (f j).1 < q ∧ q ≤ (f i).1 }
  have hSegIn : ∀ {i j : ℕ}, i < j → C.subType (seg i j) ∈ C.Btilde (false, true) := by
    intro i j hij
    have hlt : (f j).1 < (f i).1 := hfAnti hij
    have hSegConv : IsConvex (seg i j) := fun x y z hx hy hxz hzy =>
      ⟨lt_of_lt_of_le hx.1 hxz, le_trans hzy hy.2⟩
    have hSegNe : (seg i j).Nonempty := ⟨(f i).1, hlt, le_refl _⟩
    have hSegMax : hasMaxB (seg i j) = true :=
      hasMaxB_eq_true_iff.mpr ⟨(f i).1, ⟨hlt, le_refl _⟩, fun x hx => hx.2⟩
    have hSegMin : hasMinB (seg i j) = false := by
      cases h : hasMinB (seg i j)
      · rfl
      · obtain ⟨a, ha, haMin⟩ := hasMinB_eq_true_iff.mp h
        let c : ℚ := ((f j).1 + a) / 2
        have hjc : (f j).1 < c := by dsimp only [c]; linarith [ha.1]
        have hca : c < a := by dsimp only [c]; linarith [ha.1]
        exact absurd (haMin c ⟨hjc, le_trans (le_of_lt hca) ha.2⟩) (not_le.mpr hca)
    have hIcc : seg i j ⊆ Set.Icc (min (f j).1 (f i).1) (max (f j).1 (f i).1) := by
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact fun q hq => ⟨le_of_lt hq.1, hq.2⟩
    have hB := hSame (f j).1 (f j).2 (f i).1 (f i).2 (seg i j) hSegNe hSegConv hIcc
    change C.subType (seg i j) ∈ C.Btilde (hasMinB (seg i j), hasMaxB (seg i j)) at hB
    rwa [hSegMin, hSegMax] at hB
  obtain ⟨col, g, hgMono, hColEq⟩ := shRamseySeg C seg (C.subType {b})
  have hColMem : col ∈ C.Btilde (false, true) := by
    rw [← hColEq 0 1 Nat.zero_lt_one]
    exact hSegIn (hgMono Nat.zero_lt_one)
  let Kinit : Set ℚ := { q ∈ K | q ≤ (f (g 0)).1 }
  have hInitCoi : ∀ q ∈ Kinit, ∃ p : ℕ, (f (g (p + 1))).1 < q := by
    intro q hq
    obtain ⟨m₀, hm₀⟩ := hfCoi ⟨q, hq.1⟩
    refine ⟨m₀, lt_of_le_of_lt ?_ hm₀⟩
    exact hfAnti.antitone (le_trans (hgMono.id_le m₀) (le_of_lt (hgMono (Nat.lt_succ_self m₀))))
  let eInit : (Σₗ p : ℕᵒᵈ, seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))) ≃o Kinit :=
    orderIsoOfStrictMonoSurj
      (fun x => ⟨(ofLex x).2.1,
        hConv (f (g (OrderDual.ofDual (ofLex x).1 + 1))).2
          (f (g (OrderDual.ofDual (ofLex x).1))).2
          (le_of_lt (ofLex x).2.2.1) (ofLex x).2.2.2,
        le_trans (ofLex x).2.2.2 (hfAnti.antitone (hgMono.monotone (Nat.zero_le _)))⟩)
      (sigmaLex_subtype_strictMono _ (fun _ => rfl) fun {p₁ p₂} {q₁ q₂} hlt =>
        lt_of_le_of_lt q₁.2.2 (lt_of_le_of_lt
          (hfAnti.antitone (hgMono.monotone (Nat.succ_le_of_lt hlt))) q₂.2.1))
      (by
        intro ⟨q, hqK, hqLe⟩
        have hEx := hInitCoi q ⟨hqK, hqLe⟩
        let p := Nat.find hEx
        have hpGt : (f (g (p + 1))).1 < q := Nat.find_spec hEx
        have hpLe : q ≤ (f (g p)).1 := by
          cases hp : p with
          | zero => exact hqLe
          | succ p' =>
            have hNot : ¬ (f (g (p' + 1))).1 < q := Nat.find_min hEx (by omega)
            exact not_lt.mp hNot
        exact ⟨toLex ⟨OrderDual.toDual p, ⟨q, hpGt, hpLe⟩⟩, Subtype.ext rfl⟩)
  let I₀ := seg (g 0) (g 1)
  let B₀ := C.subChain I₀
  let VB₀ := C.subSets I₀
  have hInitEq : C.subType Kinit = omegaStarType col := by
    have h1 := chainType_sigmaSum_reindex (r := r) eInit
      (fun q : Kinit => C.F (denseRatColor C.hm q.1)) (C.subSets Kinit)
    have h2 := chainType_sigmaSum_sigma (r := r)
      (fun x : Σₗ p : ℕᵒᵈ, seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1)) =>
        C.F (denseRatColor C.hm (ofLex x).2.1))
      (fun j => { p | toLex (⟨eInit (ofLex p).1, (ofLex p).2⟩ :
        Σ q : Kinit, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets Kinit j })
    have h3 :
        chainType r
          (Chain.sigmaSum fun p : ℕᵒᵈ =>
            C.subChain (seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))))
          Fin.elim0
          (fun j => { p | toLex (⟨(ofLex (ofLex p).2).1.1, (ofLex (ofLex p).2).2⟩ :
            Σ q : ℚ, (C.F (denseRatColor C.hm q)).carrier) ∈ C.Vfull j }) =
        chainType r B₀.omegaStarPow Fin.elim0 (liftSetsOmegaStar B₀ VB₀) := by
      apply chainType_sigmaSum_congr
      intro p
      have hpEq : C.subType (seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))) = col :=
        hColEq (OrderDual.ofDual p) (OrderDual.ofDual p + 1) (Nat.lt_succ_self _)
      have h0Eq : C.subType I₀ = col := hColEq 0 1 Nat.zero_lt_one
      have hL :
          chainType r (C.subChain (seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))))
            Fin.elim0
            (sigmaLiftSets
              (fun c : ℕᵒᵈ =>
                C.subChain (seg (g (OrderDual.ofDual c)) (g (OrderDual.ofDual c + 1))))
              (fun j => { q | toLex (⟨(ofLex (ofLex q).2).1.1, (ofLex (ofLex q).2).2⟩ :
                Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.Vfull j }) p) =
          C.subType (seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))) := by
        congr 1; funext j; ext q; rw [mem_sigmaLiftSets]; rfl
      have hR :
          chainType r B₀ Fin.elim0
            (sigmaLiftSets (fun _ : ℕᵒᵈ => B₀) (liftSetsOmegaStar B₀ VB₀) p) =
          C.subType I₀ := by
        congr 1; funext j; ext q
        exact (mem_sigmaLiftSets (fun _ : ℕᵒᵈ => B₀) (liftSetsOmegaStar B₀ VB₀) p j q).trans Iff.rfl
      exact hL.trans (hpEq.trans (h0Eq.symm.trans hR.symm))
    exact h1.trans (h2.trans (h3.trans ((ihOmegaStar B₀ VB₀).trans
      (congrArg omegaStarType (hColEq 0 1 Nat.zero_lt_one)))))
  have hInitMax : hasMaxB Kinit = true :=
    hasMaxB_eq_true_iff.mpr ⟨(f (g 0)).1, ⟨(f (g 0)).2, le_refl _⟩, fun x hx => hx.2⟩
  have hInitMin : hasMinB Kinit = false := by
    cases h : hasMinB Kinit
    · rfl
    · obtain ⟨a, ha, haMin⟩ := hasMinB_eq_true_iff.mp h
      obtain ⟨y, hy⟩ := hNoMin ⟨a, ha.1⟩
      exact absurd (haMin y.1 ⟨y.2, le_trans (le_of_lt hy) ha.2⟩) (not_le.mpr hy)
  have hInitInB : C.InB Kinit := by
    change C.subType Kinit ∈ C.B (hasMinB Kinit, hasMaxB Kinit)
    rw [hInitEq, hInitMin, hInitMax]
    simpa [ShCtx.B] using shuffleBuckets_omegaStar_mem (rankOps k r) C.S (l1 := false)
      (rFlag := true) (by decide) hColMem
  let P : ℚ → Prop := fun q => q ≤ (f (g 0)).1
  have hDown : ∀ x y : ℚ, x ≤ y → P y → P x := fun _ _ hxy hy => le_trans hxy hy
  by_cases hSufNe : { q ∈ K | ¬ P q }.Nonempty
  · have hSufConv := (isConvex_inter_pred hConv hDown).2
    have hSufSub : { q ∈ K | ¬ P q } ⊆ Set.Icc (min (f (g 0)).1 b) (max (f (g 0)).1 b) := by
      have hbGe : (f (g 0)).1 ≤ b := hbMax (f (g 0)).1 (f (g 0)).2
      rw [min_eq_left hbGe, max_eq_right hbGe]
      exact fun q hq => ⟨le_of_lt (not_le.mp hq.2), hbMax q hq.1⟩
    have hSufInB : C.InBtilde { q ∈ K | ¬ P q } :=
      hSame (f (g 0)).1 (f (g 0)).2 b hbK _ hSufNe hSufConv hSufSub
    have hInitNe : { q ∈ K | P q }.Nonempty := ⟨(f (g 0)).1, (f (g 0)).2, le_refl _⟩
    exact C.splitInB hConv hDown hInitNe hSufNe (C.inB_to_inBtilde hInitInB) hSufInB
  · have hEqK : K = Kinit := by
      ext q; constructor
      · intro hqK; exact ⟨hqK, by_contra fun hn => hSufNe ⟨q, hqK, hn⟩⟩
      · exact fun hq => hq.1
    rwa [hEqK]

private theorem ShCtx.singleClass_ff {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    {K : Set ℚ} (hKne : K.Nonempty) (hConv : IsConvex K)
    (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    (hMin : hasMinB K = false) (hMax : hasMaxB K = false) : C.InB K := by
  classical
  have _ : Countable ℚ := countable_rat
  obtain ⟨x₀, hx₀K⟩ := hKne
  have hNoMin : ∀ x : K, ∃ y : K, y < x := by
    intro ⟨x, hxK⟩
    by_contra hall
    push Not at hall
    have hMinTrue : hasMinB K = true :=
      hasMinB_eq_true_iff.mpr ⟨x, hxK, fun y hy => hall ⟨y, hy⟩⟩
    rw [hMin] at hMinTrue; cases hMinTrue
  have hNoMax : ∀ x : K, ∃ y : K, x < y := by
    intro ⟨x, hxK⟩
    by_contra hall
    push Not at hall
    have hMaxTrue : hasMaxB K = true :=
      hasMaxB_eq_true_iff.mpr ⟨x, hxK, fun y hy => hall ⟨y, hy⟩⟩
    rw [hMax] at hMaxTrue; cases hMaxTrue
  obtain ⟨f, _, hfMono, hfCof⟩ := exists_strictMono_cofinal (⟨x₀, hx₀K⟩ : K) hNoMax
  let seg : ℕ → ℕ → Set ℚ := fun i j => { q : ℚ | (f i).1 < q ∧ q ≤ (f j).1 }
  have hSegIn : ∀ {i j : ℕ}, i < j → C.subType (seg i j) ∈ C.Btilde (false, true) := by
    intro i j hij
    have hlt : (f i).1 < (f j).1 := hfMono hij
    have hSegConv : IsConvex (seg i j) := fun x y z hx hy hxz hzy =>
      ⟨lt_of_lt_of_le hx.1 hxz, le_trans hzy hy.2⟩
    have hSegNe : (seg i j).Nonempty := ⟨(f j).1, hlt, le_refl _⟩
    have hSegMax : hasMaxB (seg i j) = true :=
      hasMaxB_eq_true_iff.mpr ⟨(f j).1, ⟨hlt, le_refl _⟩, fun x hx => hx.2⟩
    have hSegMin : hasMinB (seg i j) = false := by
      cases h : hasMinB (seg i j)
      · rfl
      · obtain ⟨a, ha, haMin⟩ := hasMinB_eq_true_iff.mp h
        let c : ℚ := ((f i).1 + a) / 2
        have hic : (f i).1 < c := by dsimp only [c]; linarith [ha.1]
        have hca : c < a := by dsimp only [c]; linarith [ha.1]
        exact absurd (haMin c ⟨hic, le_trans (le_of_lt hca) ha.2⟩) (not_le.mpr hca)
    have hIcc : seg i j ⊆ Set.Icc (min (f i).1 (f j).1) (max (f i).1 (f j).1) := by
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact fun q hq => ⟨le_of_lt hq.1, hq.2⟩
    have hB := hSame (f i).1 (f i).2 (f j).1 (f j).2 (seg i j) hSegNe hSegConv hIcc
    change C.subType (seg i j) ∈ C.Btilde (hasMinB (seg i j), hasMaxB (seg i j)) at hB
    rwa [hSegMin, hSegMax] at hB
  obtain ⟨col, g, hgMono, hColEq⟩ := shRamseySeg C seg (C.subType {x₀})
  have hColMem : col ∈ C.Btilde (false, true) := by
    rw [← hColEq 0 1 Nat.zero_lt_one]
    exact hSegIn (hgMono Nat.zero_lt_one)
  let Ktail : Set ℚ := { q ∈ K | (f (g 0)).1 < q }
  have hTailCof : ∀ q ∈ Ktail, ∃ p : ℕ, q ≤ (f (g (p + 1))).1 := by
    intro q hq
    obtain ⟨m₀, hm₀⟩ := hfCof ⟨q, hq.1⟩
    refine ⟨m₀, le_of_lt (lt_of_lt_of_le hm₀ ?_)⟩
    exact hfMono.monotone (le_trans (hgMono.id_le m₀) (le_of_lt (hgMono (Nat.lt_succ_self m₀))))
  let eTail : (Σₗ p : ℕ, seg (g p) (g (p + 1))) ≃o Ktail :=
    orderIsoOfStrictMonoSurj
      (fun x => ⟨(ofLex x).2.1,
        hConv (f (g (ofLex x).1)).2 (f (g ((ofLex x).1 + 1))).2
          (le_of_lt (ofLex x).2.2.1) (ofLex x).2.2.2,
        lt_of_le_of_lt (hfMono.monotone (hgMono.monotone (Nat.zero_le _))) (ofLex x).2.2.1⟩)
      (sigmaLex_subtype_strictMono _ (fun _ => rfl) fun {p₁ p₂} {q₁ q₂} hlt =>
        lt_of_le_of_lt q₁.2.2 (lt_of_le_of_lt
          (hfMono.monotone (hgMono.monotone (Nat.succ_le_of_lt hlt))) q₂.2.1))
      (by
        intro ⟨q, hqK, hqGt⟩
        have hEx := hTailCof q ⟨hqK, hqGt⟩
        let p := Nat.find hEx
        have hpLe : q ≤ (f (g (p + 1))).1 := Nat.find_spec hEx
        have hpGt : (f (g p)).1 < q := by
          cases hp : p with
          | zero => exact hqGt
          | succ p' =>
            have hNot : ¬ q ≤ (f (g (p' + 1))).1 := Nat.find_min hEx (by omega)
            exact not_le.mp hNot
        exact ⟨toLex ⟨p, ⟨q, hpGt, hpLe⟩⟩, Subtype.ext rfl⟩)
  let I₀ := seg (g 0) (g 1)
  let B₀ := C.subChain I₀
  let VB₀ := C.subSets I₀
  have hTailEq : C.subType Ktail = omegaType col := by
    have h1 := chainType_sigmaSum_reindex (r := r) eTail
      (fun q : Ktail => C.F (denseRatColor C.hm q.1)) (C.subSets Ktail)
    have h2 := chainType_sigmaSum_sigma (r := r)
      (fun x : Σₗ p : ℕ, seg (g p) (g (p + 1)) => C.F (denseRatColor C.hm (ofLex x).2.1))
      (fun j => { p | toLex (⟨eTail (ofLex p).1, (ofLex p).2⟩ :
        Σ q : Ktail, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets Ktail j })
    have h3 :
        chainType r (Chain.sigmaSum fun p : ℕ => C.subChain (seg (g p) (g (p + 1)))) Fin.elim0
          (fun j => { p | toLex (⟨(ofLex (ofLex p).2).1.1, (ofLex (ofLex p).2).2⟩ :
            Σ q : ℚ, (C.F (denseRatColor C.hm q)).carrier) ∈ C.Vfull j }) =
        chainType r B₀.omegaPow Fin.elim0 (liftSetsOmega B₀ VB₀) := by
      apply chainType_sigmaSum_congr
      intro p
      have hpEq : C.subType (seg (g p) (g (p + 1))) = col := hColEq p (p + 1) (Nat.lt_succ_self p)
      have h0Eq : C.subType I₀ = col := hColEq 0 1 Nat.zero_lt_one
      have hL :
          chainType r (C.subChain (seg (g p) (g (p + 1)))) Fin.elim0
            (sigmaLiftSets (fun c : ℕ => C.subChain (seg (g c) (g (c + 1))))
              (fun j => { q | toLex (⟨(ofLex (ofLex q).2).1.1, (ofLex (ofLex q).2).2⟩ :
                Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.Vfull j }) p) =
          C.subType (seg (g p) (g (p + 1))) := by
        congr 1; funext j; ext q; rw [mem_sigmaLiftSets]; rfl
      have hR :
          chainType r B₀ Fin.elim0 (sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p) =
          C.subType I₀ := by
        congr 1; funext j; ext q
        exact (mem_sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p j q).trans Iff.rfl
      exact hL.trans (hpEq.trans (h0Eq.symm.trans hR.symm))
    exact h1.trans (h2.trans (h3.trans ((ihOmega B₀ VB₀).trans
      (congrArg omegaType (hColEq 0 1 Nat.zero_lt_one)))))
  have hTailMin : hasMinB Ktail = false := by
    cases h : hasMinB Ktail
    · rfl
    · obtain ⟨a, ha, haMin⟩ := hasMinB_eq_true_iff.mp h
      let c : ℚ := ((f (g 0)).1 + a) / 2
      have h0c : (f (g 0)).1 < c := by dsimp only [c]; linarith [ha.2]
      have hca : c < a := by dsimp only [c]; linarith [ha.2]
      have hcK : c ∈ K := hConv (f (g 0)).2 ha.1 (le_of_lt h0c) (le_of_lt hca)
      exact absurd (haMin c ⟨hcK, h0c⟩) (not_le.mpr hca)
  have hTailMax : hasMaxB Ktail = false := by
    cases h : hasMaxB Ktail
    · rfl
    · obtain ⟨b, hb, hbMax⟩ := hasMaxB_eq_true_iff.mp h
      obtain ⟨y, hy⟩ := hNoMax ⟨b, hb.1⟩
      exact absurd (hbMax y.1 ⟨y.2, lt_trans hb.2 hy⟩) (not_le.mpr hy)
  have hTailInB : C.InB Ktail := by
    change C.subType Ktail ∈ C.B (hasMinB Ktail, hasMaxB Ktail)
    rw [hTailEq, hTailMin, hTailMax]
    simpa [ShCtx.B] using shuffleBuckets_omega_mem (rankOps k r) C.S (l := false) (r1 := true)
      (by decide) hColMem
  let P : ℚ → Prop := fun q => q ≤ (f (g 0)).1
  have hDown : ∀ x y : ℚ, x ≤ y → P y → P x := fun _ _ hxy hy => le_trans hxy hy
  let Kpre : Set ℚ := { q ∈ K | P q }
  have hPreNe : Kpre.Nonempty := ⟨(f (g 0)).1, (f (g 0)).2, le_refl _⟩
  have hPreConv : IsConvex Kpre := (isConvex_inter_pred hConv hDown).1
  have hPreMax : hasMaxB Kpre = true :=
    hasMaxB_eq_true_iff.mpr ⟨(f (g 0)).1, ⟨(f (g 0)).2, le_refl _⟩, fun x hx => hx.2⟩
  have hPreMin : hasMinB Kpre = false := by
    cases h : hasMinB Kpre
    · rfl
    · obtain ⟨a, ha, haMin⟩ := hasMinB_eq_true_iff.mp h
      obtain ⟨y, hy⟩ := hNoMin ⟨a, ha.1⟩
      exact absurd (haMin y.1 ⟨y.2, le_trans (le_of_lt hy) ha.2⟩) (not_le.mpr hy)
  have hPreInB : C.InB Kpre :=
    C.singleClass_ft ihOmegaStar hPreConv (fun x hx y hy => hSame x hx.1 y hy.1) hPreMin hPreMax
  have hEqTail : { q ∈ K | ¬ P q } = Ktail := by ext q; simp [P, Ktail, not_le]
  have hTailNe : { q ∈ K | ¬ P q }.Nonempty := by
    rw [hEqTail]
    obtain ⟨y, hy⟩ := hNoMax (f (g 0))
    exact ⟨y.1, y.2, hy⟩
  exact C.splitInB hConv hDown hPreNe hTailNe (C.inB_to_inBtilde hPreInB)
    (hEqTail ▸ C.inB_to_inBtilde hTailInB)

private theorem ShCtx.classInBtilde {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    {K : Set ℚ} (hKne : K.Nonempty) (hConv : IsConvex K)
    (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y) : C.InBtilde K := by
  cases hMin : hasMinB K <;> cases hMax : hasMaxB K
  · exact C.inB_to_inBtilde (C.singleClass_ff ihOmega ihOmegaStar hKne hConv hSame hMin hMax)
  · exact C.inB_to_inBtilde (C.singleClass_ft ihOmegaStar hConv hSame hMin hMax)
  · exact C.inB_to_inBtilde (C.singleClass_tf ihOmega hConv hSame hMin hMax)
  · obtain ⟨a, haK, haMin⟩ := hasMinB_eq_true_iff.mp hMin
    obtain ⟨b, hbK, hbMax⟩ := hasMaxB_eq_true_iff.mp hMax
    have hab : a ≤ b := haMin b hbK
    refine hSame a haK b hbK K hKne hConv ?_
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx => ⟨haMin x hx, hbMax x hx⟩

private theorem ShCtx.classInB_of_lt {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    {K : Set ℚ} (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    (hlt : ∃ x ∈ K, ∃ y ∈ K, x < y) : C.InB K := by
  rcases hlt with ⟨x, hxK, y, hyK, hxy⟩
  let c : ℚ := (x + y) / 2
  have hxc : x < c := by dsimp only [c]; linarith
  have hcy : c < y := by dsimp only [c]; linarith
  let P : ℚ → Prop := fun q => q < c
  have hDown : ∀ u v : ℚ, u ≤ v → P v → P u := fun _ _ huv hv => lt_of_le_of_lt huv hv
  obtain ⟨hC1, hC2⟩ := isConvex_inter_pred hConv hDown
  have h1ne : { q ∈ K | P q }.Nonempty := ⟨x, hxK, hxc⟩
  have h2ne : { q ∈ K | ¬ P q }.Nonempty := ⟨y, hyK, not_lt.mpr (le_of_lt hcy)⟩
  exact C.splitInB hConv hDown h1ne h2ne
    (C.classInBtilde ihOmega ihOmegaStar h1ne hC1 fun u hu v hv => hSame u hu.1 v hv.1)
    (C.classInBtilde ihOmega ihOmegaStar h2ne hC2 fun u hu v hv => hSame u hu.1 v hv.1)

/-! ### Density and Collapse of the Condensation Quotient -/

private theorem ShCtx.denseQ {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V)) :
    ∀ E₁ E₂ : C.Q, @LT.lt C.Q C.linearOrderQ.toLT E₁ E₂ →
      ∃ E : C.Q, @LT.lt C.Q C.linearOrderQ.toLT E₁ E ∧ @LT.lt C.Q C.linearOrderQ.toLT E E₂ := by
  let _ : LinearOrder C.Q := C.linearOrderQ
  intro E₁ E₂ hlt
  by_contra hNo
  push Not at hNo
  obtain ⟨a, rfl⟩ := Quotient.exists_rep E₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep E₂
  obtain ⟨hnab, hab⟩ := C.mkQ_lt_iff.mp hlt
  apply hnab
  intro J hJne hJconv hJsub
  rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)] at hJsub
  have hTwo : ∀ q ∈ J, C.mkQ q = C.mkQ a ∨ C.mkQ q = C.mkQ b := by
    intro q hq
    have hle1 : C.mkQ a ≤ C.mkQ q := C.mkQ_mono (hJsub hq).1
    have hle2 : C.mkQ q ≤ C.mkQ b := C.mkQ_mono (hJsub hq).2
    rcases eq_or_lt_of_le hle1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le hle2 with h2 | h2
      · exact Or.inr h2
      · exact absurd h2 (not_lt.mpr (hNo (C.mkQ q) h1))
  let P : ℚ → Prop := fun q => C.mkQ q ≤ C.mkQ a
  have hDown : ∀ x y : ℚ, x ≤ y → P y → P x := fun _ _ hxy hy => le_trans (C.mkQ_mono hxy) hy
  obtain ⟨hC1, hC2⟩ := isConvex_inter_pred hJconv hDown
  have hSame1 : ∀ x ∈ { q ∈ J | P q }, ∀ y ∈ { q ∈ J | P q }, C.Rel x y := by
    intro x hx y hy
    have hxEq : C.mkQ x = C.mkQ a := le_antisymm hx.2 (C.mkQ_mono (hJsub hx.1).1)
    have hyEq : C.mkQ y = C.mkQ a := le_antisymm hy.2 (C.mkQ_mono (hJsub hy.1).1)
    exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
  have hSame2 : ∀ x ∈ { q ∈ J | ¬ P q }, ∀ y ∈ { q ∈ J | ¬ P q }, C.Rel x y := by
    intro x hx y hy
    have hxEq : C.mkQ x = C.mkQ b := (hTwo x hx.1).resolve_left (fun h => hx.2 (le_of_eq h))
    have hyEq : C.mkQ y = C.mkQ b := (hTwo y hy.1).resolve_left (fun h => hy.2 (le_of_eq h))
    exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
  by_cases h1ne : { q ∈ J | P q }.Nonempty
  · by_cases h2ne : { q ∈ J | ¬ P q }.Nonempty
    · exact C.inB_to_inBtilde (C.splitInB hJconv hDown h1ne h2ne
        (C.classInBtilde ihOmega ihOmegaStar h1ne hC1 hSame1)
        (C.classInBtilde ihOmega ihOmegaStar h2ne hC2 hSame2))
    · have hEq : J = { q ∈ J | P q } := by
        ext q; constructor
        · intro hq; by_contra hn; exact h2ne ⟨q, hq, fun hP => hn ⟨hq, hP⟩⟩
        · exact fun hq => hq.1
      rw [hEq]; exact C.classInBtilde ihOmega ihOmegaStar h1ne hC1 hSame1
  · have hEq : J = { q ∈ J | ¬ P q } := by
      ext q; constructor
      · intro hq; exact ⟨hq, fun hP => h1ne ⟨q, hq, hP⟩⟩
      · exact fun hq => hq.1
    rw [hEq]; exact C.classInBtilde ihOmega ihOmegaStar (hEq ▸ hJne) hC2 hSame2

private theorem ShCtx.subsingletonQ {k r m n : ℕ} (C : ShCtx k r m n)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j))) :
    ∀ E₁ E₂ : C.Q, E₁ = E₂ := by
  classical
  let _ : LinearOrder C.Q := C.linearOrderQ
  have _ : Countable ℚ := countable_rat
  have _ : Countable C.Q :=
    Function.Surjective.countable (Quotient.mk'_surjective (s := C.setoid))
  have hDenseQ := C.denseQ ihOmega ihOmegaStar
  suffices hNoLt : ∀ X Y : C.Q, ¬ X < Y by
    intro E₁ E₂
    rcases lt_trichotomy E₁ E₂ with h | h | h
    · exact (hNoLt E₁ E₂ h).elim
    · exact h
    · exact (hNoLt E₂ E₁ h).elim
  intro X Y hXY
  let classSet : C.Q → Set ℚ := fun E => { q : ℚ | C.mkQ q = E }
  have hClassNe : ∀ E : C.Q, (classSet E).Nonempty := fun E => by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep E; exact ⟨q, rfl⟩
  have hClassConv : ∀ E : C.Q, IsConvex (classSet E) := by
    intro E x y z hx hy hxz hzy
    exact le_antisymm (le_trans (C.mkQ_mono hzy) (le_of_eq hy))
      (le_trans (le_of_eq hx.symm) (C.mkQ_mono hxz))
  have hClassSame : ∀ E : C.Q, ∀ x ∈ classSet E, ∀ y ∈ classSet E, C.Rel x y :=
    fun _ _ hx _ hy => C.mkQ_eq_iff.mp (hx.trans hy.symm)
  let colQ : C.Q → MSOType k r 0 (n + 1) := fun E => C.subType (classSet E)
  obtain ⟨E', E'', _, hE'lt, _, hDenseCol⟩ :=
    exists_dense_subinterval colQ hDenseQ (MSOType.allList k r 0 (n + 1)).length
      (MSOType.allList k r 0 (n + 1)).toFinset X Y hXY (List.toFinset_card_le _)
      (fun _ _ _ => List.mem_toFinset.mpr (MSOType.mem_allList k _))
  let W : Finset (MSOType k r 0 (n + 1)) :=
    Finset.univ.filter fun w => ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = w
  have hMemW : ∀ w, w ∈ W ↔ ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = w := by
    intro w; simp [W]
  obtain ⟨Emid, hE'm, hmE''⟩ := hDenseQ E' E'' hE'lt
  have hWne : W.Nonempty := ⟨colQ Emid, (hMemW _).mpr ⟨Emid, hE'm, hmE'', rfl⟩⟩
  have hWsub : ∀ w ∈ W, ∃ p : Bool × Bool, w ∈ C.Btilde p := by
    intro w hw
    obtain ⟨E, _, _, rfl⟩ := (hMemW w).mp hw
    exact ⟨(hasMinB (classSet E), hasMaxB (classSet E)),
      C.classInBtilde ihOmega ihOmegaStar (hClassNe E) (hClassConv E) (hClassSame E)⟩
  have hWcov : (∃ w ∈ W, ∃ p : Bool × Bool, w ∈ C.B p) ∨ ∀ s ∈ C.S, ∃ w ∈ W, w ∈ s.2.2 := by
    by_cases hNonSing : ∃ E : C.Q, E' < E ∧ E < E'' ∧
        ∃ x ∈ classSet E, ∃ y ∈ classSet E, x < y
    · left
      obtain ⟨E, h1, h2, hlt⟩ := hNonSing
      exact ⟨colQ E, (hMemW _).mpr ⟨E, h1, h2, rfl⟩,
        (hasMinB (classSet E), hasMaxB (classSet E)),
        C.classInB_of_lt ihOmega ihOmegaStar (hClassConv E) (hClassSame E) hlt⟩
    · right
      push Not at hNonSing
      intro s hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨F₁, hE'1, h1E''⟩ := hDenseQ E' E'' hE'lt
      obtain ⟨F₂, h12, h2E''⟩ := hDenseQ F₁ E'' h1E''
      obtain ⟨q₁, hq₁⟩ := hClassNe F₁
      obtain ⟨q₂, hq₂⟩ := hClassNe F₂
      have hq12 : q₁ < q₂ := (C.mkQ_lt_iff.mp (by rw [hq₁, hq₂]; exact h12)).2
      have hRat := isDenselyColored_iff.mp (isDenselyColored_denseRatColor C.hm)
      obtain ⟨q, hq1, hq2, hcolq⟩ := hRat.2.2.2 j q₁ q₂ hq12
      have hE'q : E' < C.mkQ q := lt_of_lt_of_le hE'1 (hq₁ ▸ C.mkQ_mono (le_of_lt hq1))
      have hqE'' : C.mkQ q < E'' := lt_of_le_of_lt (hq₂ ▸ C.mkQ_mono (le_of_lt hq2)) h2E''
      have hEqSing : classSet (C.mkQ q) = {q} := by
        ext x; constructor
        · intro hx
          rcases lt_trichotomy x q with hlt | heq | hgt
          · exact absurd hlt (not_lt.mpr (hNonSing (C.mkQ q) hE'q hqE'' x hx q rfl))
          · exact heq
          · exact absurd hgt (not_lt.mpr (hNonSing (C.mkQ q) hE'q hqE'' q rfl x hx))
        · rintro rfl; rfl
      refine ⟨colQ (C.mkQ q), (hMemW _).mpr ⟨C.mkQ q, hE'q, hqE'', rfl⟩, ?_⟩
      change C.subType (classSet (C.mkQ q)) ∈ _
      rw [hEqSing]
      have hAux : ∀ (j₁ j₂ : Fin m), j₁ = j₂ →
          C.subType {q} ∈ (chainType (r + 1) (C.F j₁) Fin.elim0 (C.VF j₁)).2.2 →
          C.subType {q} ∈ (chainType (r + 1) (C.F j₂) Fin.elim0 (C.VF j₂)).2.2 :=
        fun _ _ h => h ▸ id
      exact hAux _ _ hcolq (C.singMem q)
  have hShuffleInB : shuffleType W ∈ C.B (false, false) := by
    simpa [ShCtx.B] using shuffleBuckets_shuffle_mem (rankOps k r) C.S hWne hWsub hWcov
  obtain ⟨F₁, hE'1, h1E''⟩ := hDenseQ E' E'' hE'lt
  obtain ⟨F₂, h12, h2E''⟩ := hDenseQ F₁ E'' h1E''
  obtain ⟨a, haF₁⟩ := hClassNe F₁
  obtain ⟨b, hbF₂⟩ := hClassNe F₂
  obtain ⟨hnab, hab⟩ := (C.mkQ_lt_iff (a := a) (b := b)).mp (by rw [haF₁, hbF₂]; exact h12)
  apply hnab
  intro J hJne hJconv hJsub
  rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)] at hJsub
  let A : Set C.Q := { E : C.Q | (∃ q₁ ∈ J, C.mkQ q₁ < E) ∧ (∃ q₂ ∈ J, E < C.mkQ q₂) }
  by_cases hAne : A.Nonempty
  · have hSubJ : ∀ {E : C.Q}, E ∈ A → classSet E ⊆ J := by
      rintro E ⟨⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩ q hqE
      have h1 : q₁ < q := (C.mkQ_lt_iff.mp (hqE.symm ▸ hlt1)).2
      have h2 : q < q₂ := (C.mkQ_lt_iff.mp (hqE.symm ▸ hlt2)).2
      exact hJconv hq₁ hq₂ (le_of_lt h1) (le_of_lt h2)
    have hAin : ∀ E ∈ A, E' < E ∧ E < E'' := by
      rintro E ⟨⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      exact ⟨lt_trans (lt_of_lt_of_le hE'1 (haF₁ ▸ C.mkQ_mono (hJsub hq₁).1)) hlt1,
        lt_trans hlt2 (lt_of_le_of_lt (hbF₂ ▸ C.mkQ_mono (hJsub hq₂).2) h2E'')⟩
    have hANoMin : ∀ E : A, ∃ E₀ : A, E₀ < E := by
      rintro ⟨E, ⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      obtain ⟨E₀, h10, h0E⟩ := hDenseQ (C.mkQ q₁) E hlt1
      exact ⟨⟨E₀, ⟨q₁, hq₁, h10⟩, ⟨q₂, hq₂, lt_trans h0E hlt2⟩⟩, h0E⟩
    have hANoMax : ∀ E : A, ∃ E₀ : A, E < E₀ := by
      rintro ⟨E, ⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      obtain ⟨E₀, hE0, h02⟩ := hDenseQ E (C.mkQ q₂) hlt2
      exact ⟨⟨E₀, ⟨q₁, hq₁, lt_trans hlt1 hE0⟩, ⟨q₂, hq₂, h02⟩⟩, hE0⟩
    let JA : Set ℚ := { q ∈ J | C.mkQ q ∈ A }
    have hJAeq : ∀ q : ℚ, q ∈ JA ↔ C.mkQ q ∈ A := fun q =>
      ⟨fun h => h.2, fun h => ⟨hSubJ h rfl, h⟩⟩
    have hJAne : JA.Nonempty := by
      obtain ⟨E₀, hE₀⟩ := hAne
      obtain ⟨q₀, hq₀⟩ := hClassNe E₀
      exact ⟨q₀, (hJAeq q₀).mpr (hq₀.symm ▸ hE₀)⟩
    have hJAMin : hasMinB JA = false := by
      cases h : hasMinB JA
      · rfl
      · obtain ⟨q₀, hq₀, hMinQ⟩ := hasMinB_eq_true_iff.mp h
        obtain ⟨⟨E₀, hE₀⟩, hlt⟩ := hANoMin ⟨C.mkQ q₀, hq₀.2⟩
        obtain ⟨q₁, hq₁⟩ := hClassNe E₀
        have hq1lt : q₁ < q₀ := (C.mkQ_lt_iff.mp (hq₁.symm ▸ hlt)).2
        exact absurd (hMinQ q₁ ((hJAeq q₁).mpr (hq₁.symm ▸ hE₀))) (not_le.mpr hq1lt)
    have hJAMax : hasMaxB JA = false := by
      cases h : hasMaxB JA
      · rfl
      · obtain ⟨q₀, hq₀, hMaxQ⟩ := hasMaxB_eq_true_iff.mp h
        obtain ⟨⟨E₀, hE₀⟩, hlt⟩ := hANoMax ⟨C.mkQ q₀, hq₀.2⟩
        obtain ⟨q₁, hq₁⟩ := hClassNe E₀
        have hq0lt : q₀ < q₁ := (C.mkQ_lt_iff.mp (hq₁.symm ▸ hlt)).2
        exact absurd (hMaxQ q₁ ((hJAeq q₁).mpr (hq₁.symm ▸ hE₀))) (not_le.mpr hq0lt)
    let eW : W ≃ Fin W.card := W.equivFin
    have hwPos : 0 < W.card := Finset.card_pos.mpr hWne
    let Wseq : Fin W.card → MSOType k r 0 (n + 1) := fun i => (eW.symm i).1
    have hImgW : Finset.univ.image Wseq = W := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Wseq]
      constructor
      · rintro ⟨i, rfl⟩; exact (eW.symm i).2
      · intro hw; exact ⟨eW ⟨w, hw⟩, by simp⟩
    have hRepW : ∀ i : Fin W.card, ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = Wseq i := fun i =>
      (hMemW (Wseq i)).mp (eW.symm i).2
    choose repE hrepE1 hrepE2 hrepCol using hRepW
    let G : Fin W.card → Chain.{0} k := fun i => C.subChain (classSet (repE i))
    let VG : ∀ i : Fin W.card, Fin (n + 1) → Set (G i).carrier := fun i =>
      C.subSets (classSet (repE i))
    let cA : A → Fin W.card := fun E =>
      eW ⟨colQ E.1, (hMemW _).mpr ⟨E.1, (hAin E.1 E.2).1, (hAin E.1 E.2).2, rfl⟩⟩
    have hcADense : IsDenselyColored cA := by
      rw [isDenselyColored_iff]
      obtain ⟨E₀, hE₀⟩ := hAne
      refine ⟨⟨⟨E₀, hE₀⟩⟩, ⟨hANoMin⟩, ⟨hANoMax⟩, ?_⟩
      intro i ⟨Ea, hEa⟩ ⟨Eb, hEb⟩ hlt
      obtain ⟨Erep, h1, h2, hcol⟩ := hDenseCol (Wseq i)
        ⟨repE i, hrepE1 i, hrepE2 i, hrepCol i⟩ Ea Eb
        (le_of_lt (hAin Ea hEa).1) hlt (le_of_lt (hAin Eb hEb).2)
      have hErepA : Erep ∈ A :=
        ⟨let ⟨q₁, hq₁, hlt1⟩ := hEa.1; ⟨q₁, hq₁, lt_trans hlt1 h1⟩,
         let ⟨q₂, hq₂, hlt2⟩ := hEb.2; ⟨q₂, hq₂, lt_trans h2 hlt2⟩⟩
      refine ⟨⟨Erep, hErepA⟩, h1, h2, ?_⟩
      change eW ⟨colQ Erep, _⟩ = i
      apply eW.symm.injective
      apply Subtype.ext
      simp only [Equiv.symm_apply_apply]
      exact hcol
    obtain ⟨eA, heA⟩ := cantor_back_and_forth hcADense (isDenselyColored_denseRatColor hwPos)
    let eJA : (Σₗ E : A, classSet E.1) ≃o JA :=
      orderIsoOfStrictMonoSurj
        (fun x => ⟨(ofLex x).2.1, (hJAeq _).mpr ((ofLex x).2.2.symm ▸ (ofLex x).1.2)⟩)
        (by
          intro x y hxy
          obtain ⟨⟨Ea, ⟨qa, hqa⟩⟩, rfl⟩ := toLex.surjective x
          obtain ⟨⟨Eb, ⟨qb, hqb⟩⟩, rfl⟩ := toLex.surjective y
          apply Subtype.mk_lt_mk.mpr
          rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
          · exact (C.mkQ_lt_iff.mp (hqa.symm ▸ hqb.symm ▸ hlt)).2
          · subst heq; exact hlt)
        (by
          intro ⟨q, hq⟩
          exact ⟨toLex ⟨⟨C.mkQ q, hq.2⟩, ⟨q, rfl⟩⟩, Subtype.ext rfl⟩)
    have hJAeqShuffle : C.subType JA = shuffleType W := by
      have h1 := chainType_sigmaSum_reindex (r := r) eJA
        (fun q : JA => C.F (denseRatColor C.hm q.1)) (C.subSets JA)
      have h2 := chainType_sigmaSum_sigma (r := r)
        (fun x : Σₗ E : A, classSet E.1 => C.F (denseRatColor C.hm (ofLex x).2.1))
        (fun j => { p | toLex (⟨eJA (ofLex p).1, (ofLex p).2⟩ :
          Σ q : JA, (C.F (denseRatColor C.hm q.1)).carrier) ∈ C.subSets JA j })
      have h3 :
          chainType r (Chain.sigmaSum fun E : A => C.subChain (classSet E.1)) Fin.elim0
            (fun j => { p | toLex (⟨(ofLex (ofLex p).2).1.1, (ofLex (ofLex p).2).2⟩ :
              Σ q : ℚ, (C.F (denseRatColor C.hm q)).carrier) ∈ C.Vfull j }) =
          chainType r (Chain.sigmaSum fun E : A => G (cA E)) Fin.elim0
            (fun j => { p | (ofLex p).2 ∈ VG (cA (ofLex p).1) j }) := by
        apply chainType_sigmaSum_congr
        intro E
        have hL :
            chainType r (C.subChain (classSet E.1)) Fin.elim0
              (sigmaLiftSets (fun E' : A => C.subChain (classSet E'.1))
                (fun j => { q | toLex (⟨(ofLex (ofLex q).2).1.1, (ofLex (ofLex q).2).2⟩ :
                  Σ q' : ℚ, (C.F (denseRatColor C.hm q')).carrier) ∈ C.Vfull j }) E) =
            colQ E.1 := by
          congr 1; funext j; ext q; rw [mem_sigmaLiftSets]; rfl
        have hR :
            chainType r (G (cA E)) Fin.elim0
              (sigmaLiftSets (fun E' : A => G (cA E'))
                (fun j => { q | (ofLex q).2 ∈ VG (cA (ofLex q).1) j }) E) =
            Wseq (cA E) := by
          rw [← hrepCol (cA E)]
          congr 1; funext j; ext q; rw [mem_sigmaLiftSets]; rfl
        have hEqCol : colQ E.1 = Wseq (cA E) := by
          dsimp only [Wseq, cA]; simp only [Equiv.symm_apply_apply]
        exact hL.trans (hEqCol.trans hR.symm)
      have h4 := chainType_sigmaSum_colorIso (r := r) eA (c₁ := cA)
        (c₂ := denseRatColor hwPos) heA G VG
      have h6 : Finset.univ.image (fun i => chainType r (G i) Fin.elim0 (VG i)) = W := by
        have hFun : (fun i => chainType r (G i) Fin.elim0 (VG i)) = Wseq := funext hrepCol
        rw [hFun, hImgW]
      exact h1.trans (h2.trans (h3.trans (h4.trans ((ihShuffle hwPos G VG).trans
        (congrArg shuffleType h6)))))
    have hJAInB : C.InB JA := by
      change C.subType JA ∈ C.B (hasMinB JA, hasMaxB JA)
      rw [hJAeqShuffle, hJAMin, hJAMax]
      exact hShuffleInB
    let Pleft : ℚ → Prop := fun q => ∀ E ∈ A, C.mkQ q < E
    have hDownLeft : ∀ x y : ℚ, x ≤ y → Pleft y → Pleft x :=
      fun _ _ hxy hy E hE => lt_of_le_of_lt (C.mkQ_mono hxy) (hy E hE)
    obtain ⟨hConvL, hConvGe⟩ := isConvex_inter_pred hJconv hDownLeft
    have hSameL : ∀ x ∈ { q ∈ J | Pleft q }, ∀ y ∈ { q ∈ J | Pleft q }, C.Rel x y := by
      intro x hx y hy
      apply C.mkQ_eq_iff.mp
      obtain ⟨E₀, hE₀⟩ := hAne
      rcases lt_trichotomy (C.mkQ x) (C.mkQ y) with hlt | heq | hgt
      · have hyA : C.mkQ y ∈ A :=
          ⟨⟨x, hx.1, hlt⟩, let ⟨q₂, hq₂, h2⟩ := hE₀.2; ⟨q₂, hq₂, lt_trans (hy.2 E₀ hE₀) h2⟩⟩
        exact absurd (hy.2 (C.mkQ y) hyA) (lt_irrefl _)
      · exact heq
      · have hxA : C.mkQ x ∈ A :=
          ⟨⟨y, hy.1, hgt⟩, let ⟨q₂, hq₂, h2⟩ := hE₀.2; ⟨q₂, hq₂, lt_trans (hx.2 E₀ hE₀) h2⟩⟩
        exact absurd (hx.2 (C.mkQ x) hxA) (lt_irrefl _)
    let Jge : Set ℚ := { q ∈ J | ¬ Pleft q }
    let Pmid : ℚ → Prop := fun q => ∃ E ∈ A, C.mkQ q ≤ E
    have hDownMid : ∀ x y : ℚ, x ≤ y → Pmid y → Pmid x := fun _ _ hxy ⟨E, hE, hyE⟩ =>
      ⟨E, hE, le_trans (C.mkQ_mono hxy) hyE⟩
    have hEqMid : { q ∈ Jge | Pmid q } = JA := by
      ext q; constructor
      · rintro ⟨⟨hqJ, hNotL⟩, ⟨E₂, hE₂, hqE₂⟩⟩
        dsimp only [Pleft] at hNotL
        push Not at hNotL
        obtain ⟨E₁, hE₁, hE₁q⟩ := hNotL
        refine ⟨hqJ, ?_, ?_⟩
        · obtain ⟨q₁, hq₁, hlt1⟩ := hE₁.1; exact ⟨q₁, hq₁, lt_of_lt_of_le hlt1 hE₁q⟩
        · obtain ⟨q₂, hq₂, hlt2⟩ := hE₂.2; exact ⟨q₂, hq₂, lt_of_le_of_lt hqE₂ hlt2⟩
      · intro hq
        exact ⟨⟨hq.1, fun hAll => lt_irrefl _ (hAll (C.mkQ q) hq.2)⟩, ⟨C.mkQ q, hq.2, le_refl _⟩⟩
    have hSameR : ∀ x ∈ { q ∈ Jge | ¬ Pmid q }, ∀ y ∈ { q ∈ Jge | ¬ Pmid q }, C.Rel x y := by
      intro x hx y hy
      apply C.mkQ_eq_iff.mp
      obtain ⟨E₀, hE₀⟩ := hAne
      have hxGt : ∀ E ∈ A, E < C.mkQ x := fun E hE => not_le.mp fun hle => hx.2 ⟨E, hE, hle⟩
      have hyGt : ∀ E ∈ A, E < C.mkQ y := fun E hE => not_le.mp fun hle => hy.2 ⟨E, hE, hle⟩
      rcases lt_trichotomy (C.mkQ x) (C.mkQ y) with hlt | heq | hgt
      · have hxA : C.mkQ x ∈ A :=
          ⟨let ⟨q₁, hq₁, h1⟩ := hE₀.1; ⟨q₁, hq₁, lt_trans h1 (hxGt E₀ hE₀)⟩, ⟨y, hy.1.1, hlt⟩⟩
        exact absurd (hxGt (C.mkQ x) hxA) (lt_irrefl _)
      · exact heq
      · have hyA : C.mkQ y ∈ A :=
          ⟨let ⟨q₁, hq₁, h1⟩ := hE₀.1; ⟨q₁, hq₁, lt_trans h1 (hyGt E₀ hE₀)⟩, ⟨x, hx.1.1, hgt⟩⟩
        exact absurd (hyGt (C.mkQ y) hyA) (lt_irrefl _)
    have hGeInBtilde : C.InBtilde Jge := by
      by_cases hRne : { q ∈ Jge | ¬ Pmid q }.Nonempty
      · have hConvR := (isConvex_inter_pred hConvGe hDownMid).2
        exact C.inB_to_inBtilde (C.splitInB hConvGe hDownMid (hEqMid.symm ▸ hJAne) hRne
          (hEqMid.symm ▸ C.inB_to_inBtilde hJAInB)
          (C.classInBtilde ihOmega ihOmegaStar hRne hConvR hSameR))
      · have hEq : Jge = JA := by
          rw [← hEqMid]; ext q; constructor
          · intro hq; by_contra hn; exact hRne ⟨q, hq, fun hP => hn ⟨hq, hP⟩⟩
          · exact fun hq => hq.1
        rw [hEq]; exact C.inB_to_inBtilde hJAInB
    have hGeNe : Jge.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hJAne
      exact ⟨q₀, hq₀.1, fun hAll => lt_irrefl _ (hAll (C.mkQ q₀) hq₀.2)⟩
    by_cases hLne : { q ∈ J | Pleft q }.Nonempty
    · exact C.inB_to_inBtilde (C.splitInB hJconv hDownLeft hLne hGeNe
        (C.classInBtilde ihOmega ihOmegaStar hLne hConvL hSameL) hGeInBtilde)
    · have hEq : J = Jge := by
        ext q; constructor
        · intro hq; exact ⟨hq, fun hP => hLne ⟨q, hq, hP⟩⟩
        · exact fun hq => hq.1
      rw [hEq]; exact hGeInBtilde
  · obtain ⟨q₀, hq₀J⟩ := hJne
    by_cases hAllSame : ∀ q ∈ J, C.mkQ q = C.mkQ q₀
    · exact C.classInBtilde ihOmega ihOmegaStar ⟨q₀, hq₀J⟩ hJconv
        (fun x hx y hy => C.mkQ_eq_iff.mp ((hAllSame x hx).trans (hAllSame y hy).symm))
    · push Not at hAllSame
      obtain ⟨q₁, hq₁J, hq₁ne⟩ := hAllSame
      let Elo := min (C.mkQ q₀) (C.mkQ q₁)
      let Ehi := max (C.mkQ q₀) (C.mkQ q₁)
      have hLoLtHi : Elo < Ehi := by
        rcases lt_or_gt_of_ne hq₁ne with hlt | hgt
        · simp [Elo, Ehi, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hlt]
        · simp [Elo, Ehi, min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt), hgt]
      have hLoMem : ∃ q ∈ J, C.mkQ q = Elo := by
        rcases le_total (C.mkQ q₀) (C.mkQ q₁) with h | h
        · exact ⟨q₀, hq₀J, (min_eq_left h).symm⟩
        · exact ⟨q₁, hq₁J, (min_eq_right h).symm⟩
      have hHiMem : ∃ q ∈ J, C.mkQ q = Ehi := by
        rcases le_total (C.mkQ q₀) (C.mkQ q₁) with h | h
        · exact ⟨q₁, hq₁J, (max_eq_right h).symm⟩
        · exact ⟨q₀, hq₀J, (max_eq_left h).symm⟩
      obtain ⟨qL, hqLJ, hqLEq⟩ := hLoMem
      obtain ⟨qH, hqHJ, hqHEq⟩ := hHiMem
      have hTwo : ∀ q ∈ J, C.mkQ q = Elo ∨ C.mkQ q = Ehi := by
        intro q hqJ
        rcases lt_trichotomy (C.mkQ q) Elo with h1 | h1 | h1
        · exact absurd ⟨Elo, ⟨q, hqJ, h1⟩, ⟨qH, hqHJ, hqHEq.symm ▸ hLoLtHi⟩⟩ hAne
        · exact Or.inl h1
        · rcases lt_trichotomy (C.mkQ q) Ehi with h2 | h2 | h2
          · exact absurd ⟨C.mkQ q, ⟨qL, hqLJ, hqLEq.symm ▸ h1⟩, ⟨qH, hqHJ, hqHEq.symm ▸ h2⟩⟩ hAne
          · exact Or.inr h2
          · exact absurd ⟨Ehi, ⟨qL, hqLJ, hqLEq.symm ▸ hLoLtHi⟩, ⟨q, hqJ, h2⟩⟩ hAne
      let P : ℚ → Prop := fun q => C.mkQ q ≤ Elo
      have hDown : ∀ x y : ℚ, x ≤ y → P y → P x := fun _ _ hxy hy => le_trans (C.mkQ_mono hxy) hy
      obtain ⟨hC1, hC2⟩ := isConvex_inter_pred hJconv hDown
      have h1ne : { q ∈ J | P q }.Nonempty := ⟨qL, hqLJ, le_of_eq hqLEq⟩
      have h2ne : { q ∈ J | ¬ P q }.Nonempty := ⟨qH, hqHJ, not_le.mpr (hqHEq.symm ▸ hLoLtHi)⟩
      have hSame1 : ∀ x ∈ { q ∈ J | P q }, ∀ y ∈ { q ∈ J | P q }, C.Rel x y := by
        intro x hx y hy
        have hxEq : C.mkQ x = Elo :=
          (hTwo x hx.1).resolve_right (fun h => not_le.mpr hLoLtHi (h ▸ hx.2))
        have hyEq : C.mkQ y = Elo :=
          (hTwo y hy.1).resolve_right (fun h => not_le.mpr hLoLtHi (h ▸ hy.2))
        exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
      have hSame2 : ∀ x ∈ { q ∈ J | ¬ P q }, ∀ y ∈ { q ∈ J | ¬ P q }, C.Rel x y := by
        intro x hx y hy
        have hxEq : C.mkQ x = Ehi := (hTwo x hx.1).resolve_left (fun h => hx.2 (le_of_eq h))
        have hyEq : C.mkQ y = Ehi := (hTwo y hy.1).resolve_left (fun h => hy.2 (le_of_eq h))
        exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
      exact C.inB_to_inBtilde (C.splitInB hJconv hDown h1ne h2ne
        (C.classInBtilde ihOmega ihOmegaStar h1ne hC1 hSame1)
        (C.classInBtilde ihOmega ihOmegaStar h2ne hC2 hSame2))

/-- Completeness of `shuffleBuckets (rankOps k r)` at rank `r + 1`: every subset `T` of
`Chain.shuffle hm F` yields a rank-`r` extension type in bucket `(false, false)`. -/
theorem shuffleStep_so_complete {k r m n : ℕ} (hm : 0 < m)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j)))
    (F : Fin m → Chain.{0} k) (VF : ∀ j : Fin m, Fin n → Set (F j).carrier)
    (T : Set (Chain.shuffle hm F).carrier) :
    chainType r (Chain.shuffle hm F) Fin.elim0 (Fin.snoc (liftSetsShuffle hm F VF) T) ∈
      shuffleBuckets (rankOps k r)
        (Finset.univ.image fun j => chainType (r + 1) (F j) Fin.elim0 (VF j)) (false, false) := by
  let C : ShCtx k r m n := ⟨hm, F, VF, T⟩
  have hSubQ := C.subsingletonQ ihOmega ihOmegaStar ihShuffle
  have hUnivInB : C.InB (Set.univ : Set ℚ) :=
    C.classInB_of_lt ihOmega ihOmegaStar (fun _ _ _ _ _ _ _ => trivial)
      (fun x _ y _ => C.mkQ_eq_iff.mp (hSubQ (C.mkQ x) (C.mkQ y)))
      ⟨0, trivial, 1, trivial, zero_lt_one⟩
  have hUnivMin : hasMinB (Set.univ : Set ℚ) = false := by
    cases h : hasMinB (Set.univ : Set ℚ)
    · rfl
    · obtain ⟨a, _, haMin⟩ := hasMinB_eq_true_iff.mp h
      have hle := haMin (a - 1) trivial; linarith
  have hUnivMax : hasMaxB (Set.univ : Set ℚ) = false := by
    cases h : hasMaxB (Set.univ : Set ℚ)
    · rfl
    · obtain ⟨b, _, hbMax⟩ := hasMaxB_eq_true_iff.mp h
      have hle := hbMax (b + 1) trivial; linarith
  change C.subType Set.univ ∈ C.B (hasMinB Set.univ, hasMaxB Set.univ) at hUnivInB
  rw [hUnivMin, hUnivMax] at hUnivInB
  let eUniv : (Set.univ : Set ℚ) ≃o ℚ :=
    orderIsoOfStrictMonoSurj Subtype.val (fun _ _ h => h) (fun q => ⟨⟨q, trivial⟩, rfl⟩)
  have hEqUniv :
      chainType r (Chain.shuffle hm F) Fin.elim0 C.Vfull = C.subType Set.univ :=
    chainType_sigmaSum_reindex (r := r) eUniv (fun q : ℚ => F (denseRatColor hm q)) C.Vfull
  exact hEqUniv.symm ▸ hUnivInB

/-! ### Mutual Rank Induction and Exact Composition Theorems -/

private theorem atomicType_zero_eq {k n : ℕ} (a b : AtomicType k 0 n) : a = b := by
  ext i j
  · exact i.elim0
  · exact i.elim0
  · exact j.elim0
  · exact j.elim0

/-- Joint rank induction establishing exact computable formulas for `omegaPow`, `omegaStarPow`,
and `Chain.shuffle` at every quantifier rank `r : ℕ`. -/
private theorem composition_exact (k : ℕ) : ∀ r : ℕ,
    (∀ {n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V)) ∧
    (∀ {n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V)) ∧
    (∀ {m n : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k)
      (VF : ∀ j : Fin m, Fin n → Set (F j).carrier),
      chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF) =
        shuffleType (Finset.univ.image fun j => chainType r (F j) Fin.elim0 (VF j)))
  | 0 =>
      ⟨fun _ _ => atomicType_zero_eq _ _,
       fun _ _ => atomicType_zero_eq _ _,
       fun _ _ _ => atomicType_zero_eq _ _⟩
  | r + 1 => by
      obtain ⟨ihOmega, ihOmegaStar, ihShuffle⟩ := composition_exact k r
      refine ⟨fun M V => omegaStep_exact ihOmega M V,
        fun M V => omegaStarStep_exact ihOmegaStar M V, ?_⟩
      intro m n hm F VF
      let S := Finset.univ.image fun j : Fin m => chainType (r + 1) (F j) Fin.elim0 (VF j)
      have hSne : S.Nonempty :=
        ⟨chainType (r + 1) (F ⟨0, hm⟩) Fin.elim0 (VF ⟨0, hm⟩),
          Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
      change chainType (r + 1) (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF) =
        shuffleType S
      rw [shuffleType_succ hSne]
      refine Prod.ext (atomicType_zero_eq _ _) (Prod.ext ?_ ?_)
      · exact shuffleStep_fo_exact hm ihShuffle F VF
      · ext τ
        rw [mem_chainType_soSet]
        constructor
        · rintro ⟨T, rfl⟩
          exact shuffleStep_so_complete hm ihOmega ihOmegaStar ihShuffle F VF T
        · intro hτ
          have h := shuffleStep_so_sound hm ihOmega ihOmegaStar ihShuffle F VF hτ
          exact (mem_chainType_soSet _ _ _ _).mp h

/-- Exact computable MSO type of the `ω`-power `M.omegaPow`. -/
theorem chainType_omegaPow {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
      omegaType (chainType r M Fin.elim0 V) :=
  (composition_exact k r).1 M V

/-- Exact computable MSO type of the `ω*`-power `M.omegaStarPow`. -/
theorem chainType_omegaStarPow {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
      omegaStarType (chainType r M Fin.elim0 V) :=
  (composition_exact k r).2.1 M V

/-- Exact computable MSO type of the dense shuffle `Chain.shuffle hm F`. -/
theorem chainType_shuffle {k r m n : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k)
    (VF : ∀ j : Fin m, Fin n → Set (F j).carrier) :
    chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF) =
      shuffleType (Finset.univ.image fun j => chainType r (F j) Fin.elim0 (VF j)) :=
  (composition_exact k r).2.2 hm F VF

/-- Exact computable sentence type of `M.omegaPow`. -/
theorem chainSentType_omegaPow {k r : ℕ} (M : Chain.{0} k) :
    chainSentType r M.omegaPow = omegaType (chainSentType r M) := by
  have h := chainType_omegaPow (r := r) M Fin.elim0
  have h0 : liftSetsOmega M (Fin.elim0 : Fin 0 → Set M.carrier) = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h0] at h
  exact h

/-- Exact computable sentence type of `M.omegaStarPow`. -/
theorem chainSentType_omegaStarPow {k r : ℕ} (M : Chain.{0} k) :
    chainSentType r M.omegaStarPow = omegaStarType (chainSentType r M) := by
  have h := chainType_omegaStarPow (r := r) M Fin.elim0
  have h0 : liftSetsOmegaStar M (Fin.elim0 : Fin 0 → Set M.carrier) = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h0] at h
  exact h

/-- Exact computable sentence type of `Chain.shuffle hm F`. -/
theorem chainSentType_shuffle {k r m : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k) :
    chainSentType r (Chain.shuffle hm F) =
      shuffleType (Finset.univ.image fun j => chainSentType r (F j)) := by
  have h := chainType_shuffle (r := r) hm F (fun _ => Fin.elim0)
  have h0 : liftSetsShuffle hm F (fun _ => (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h0] at h
  exact h

end Papers.arxiv_2605_18248

end
