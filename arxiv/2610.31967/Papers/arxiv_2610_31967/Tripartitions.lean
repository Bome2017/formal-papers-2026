module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.AffixCoflip
import Mathlib.Data.List.Infix

/-!
# Tripartitions, Bridges, Tunnels, Cappedness, and Blocking

This module develops the tripartition, bridge, tunnel, cappedness, extension, and blocking
predicates from Sections 2.2, 6, and 7 of Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`), together with their symmetry, reversal duality, and structural lemmas:

- `{p, q}`-tripartitions and dual `{p, q}`-tripartitions (`IsTripartition`,
  `IsDualTripartitionWith`, `IsDualTripartition`, `HasDualTripartition`), including the counterpart
  duality theorem `IsDualTripartitionWith.counterpart` (`lem-counterpartIsDualpqbridge`) and
  counterpart uniqueness for nonempty `β` (`IsDualTripartitionWith.eq_of_beta_ne_nil`).
- Bridges and dual bridges (`IsBridge`, `IsDualBridgeWith`, `IsDualBridge`), including flip
  preservation (`IsBridge.flip`, `IsDualBridgeWith.counterpart`).
- Tunnels (`IsTunnelWith`, `IsTunnel`) and their reversal duality under compatibility.
- Capped, extendable, capped-bridged, and blocked sequences (`IsCappedSufSeq`, `IsCappedPreSeq`,
  `IsExtendableSufSeq`, `IsExtendablePreSeq`, `IsCappedBridgedWith`, `IsCappedBridged`,
  `IsBlockedSufSeq`, `IsBlockedPreSeq`), including non-extendability of tight capped sequences and
  `IsCappedBridgedWith.beta_ne_nil`.

## Main declarations

- `Papers.arxiv_2610_31967.IsTripartition`,
  `Papers.arxiv_2610_31967.IsDualTripartitionWith`,
  `Papers.arxiv_2610_31967.IsDualTripartition`, `Papers.arxiv_2610_31967.HasDualTripartition`:
  tripartitions and dual tripartitions.
- `Papers.arxiv_2610_31967.IsDualTripartitionWith.counterpart`: `lem-counterpartIsDualpqbridge`.
- `Papers.arxiv_2610_31967.IsBridge`, `Papers.arxiv_2610_31967.IsDualBridge`,
  `Papers.arxiv_2610_31967.IsTunnel`: bridges, dual bridges, and tunnels.
- `Papers.arxiv_2610_31967.IsCappedSufSeq`, `Papers.arxiv_2610_31967.IsExtendableSufSeq`,
  `Papers.arxiv_2610_31967.IsCappedBridgedWith`, `Papers.arxiv_2610_31967.IsBlockedSufSeq`:
  cappedness, extendability, capped-bridged pairs, and blocking.

## Source correspondence

- Section 2.2 (`subsec-fullAlgo`): `IsTripartition`, `IsDualTripartition`, `IsBridge`,
  `IsDualBridge`, `IsCappedSufSeq`, `IsCappedPreSeq`, `IsCappedBridged`.
- Section 6 (`sec:tunnelsOLseqs`): `IsTunnel`.
- Section 7: `lem-counterpartIsDualpqbridge`, `IsExtendableSufSeq`, `IsExtendablePreSeq`,
  `IsBlockedSufSeq`, `IsBlockedPreSeq`.

## Formalization Notes

- None for `IsDualTripartitionWith.counterpart` (`β = []` and `β ≠ []` are handled explicitly;
  counterpart uniqueness requires `β ≠ []` and compatibility).
- Note that `IsCappedSufSeq.not_extendable` and `IsCappedPreSeq.not_extendable` require tightness
  (`IsTightSufSeq` / `IsTightPreSeq`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section Tripartitions

variable {A : Type*}

private lemma isPrefix_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have htk := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at htk
  exact ha.trans htk.symm

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_le ha hb (by simpa using hlen)

private lemma eq_of_isPrefix_len' {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hlen]

private lemma eq_of_isSuffix_len' {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

/-- `(α, β, γ)` is a `{p, q}`-tripartition (`L1147`): `α ++ β ++ γ ∈ {p, q}`, `α` and `γ` are
2-way `{p, q}`-borders distinct from their flips, and either `β ≠ mflp p q α β γ` or `β = []`. -/
def IsTripartition (p q α β γ : List A) : Prop :=
  InPair p q (α ++ β ++ γ) ∧
  IsTwoWayBorder p q α ∧
  IsTwoWayBorder p q γ ∧
  α ≠ flp p q α ∧
  γ ≠ flp p q γ ∧
  (β ≠ mflp p q α β γ ∨ β = [])

lemma isTripartition_def (p q α β γ : List A) :
    IsTripartition p q α β γ =
      (InPair p q (α ++ β ++ γ) ∧ IsTwoWayBorder p q α ∧ IsTwoWayBorder p q γ ∧
        α ≠ flp p q α ∧ γ ≠ flp p q γ ∧ (β ≠ mflp p q α β γ ∨ β = [])) := rfl

@[simp, grind =] lemma isTripartition_iff {p q α β γ : List A} :
    IsTripartition p q α β γ ↔
      InPair p q (α ++ β ++ γ) ∧ IsTwoWayBorder p q α ∧ IsTwoWayBorder p q γ ∧
        α ≠ flp p q α ∧ γ ≠ flp p q γ ∧ (β ≠ mflp p q α β γ ∨ β = []) := Iff.rfl

lemma IsTripartition.alpha_ne_nil {p q α β γ : List A} (h : IsTripartition p q α β γ) :
    α ≠ [] := by
  intro ha; apply h.2.2.2.1; subst ha; simp

lemma IsTripartition.gamma_ne_nil {p q α β γ : List A} (h : IsTripartition p q α β γ) :
    γ ≠ [] := by
  intro hg; apply h.2.2.2.2.1; subst hg; simp

lemma IsTripartition.symm {p q α β γ : List A} (h : IsTripartition p q α β γ) :
    IsTripartition q p α β γ := by
  refine ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, ?_, ?_, ?_⟩
  · simpa [flp_symm] using h.2.2.2.1
  · simpa [flp_symm] using h.2.2.2.2.1
  · simpa [mflp_symm] using h.2.2.2.2.2

lemma isTripartition_symm {p q α β γ : List A} :
    IsTripartition p q α β γ ↔ IsTripartition q p α β γ :=
  ⟨IsTripartition.symm, IsTripartition.symm⟩

lemma IsTripartition.flip {p q α β γ : List A} (hpq : p.length = q.length)
    (h : IsTripartition p q α β γ) :
    IsTripartition p q (flp p q α) (mflp p q α β γ) (flp p q γ) := by
  obtain ⟨b, hb⟩ := inPair_iff_exists_pickPair.mp h.1
  have hflip := pickPair_eq_pflp_mflp_sflp hpq hb
  rw [← flp_def, ← h.2.2.1.flp_eq_sflp] at hflip
  have hmem : InPair p q (flp p q α ++ mflp p q α β γ ++ flp p q γ) :=
    inPair_iff_exists_pickPair.mpr ⟨!b, hflip.symm⟩
  obtain ⟨_, hm2⟩ :=
    mflp_eq_of_tripartition_flip hb hflip.symm (length_flp hpq) (length_mflp hpq)
  refine ⟨hmem, h.2.1.flp_isTwoWayBorder hpq, h.2.2.1.flp_isTwoWayBorder hpq, ?_, ?_, ?_⟩
  · intro heq; rw [h.2.1.flp_flp hpq] at heq; exact h.2.2.2.1 heq.symm
  · intro heq; rw [h.2.2.1.flp_flp hpq] at heq; exact h.2.2.2.2.1 heq.symm
  · rw [hm2]
    rcases h.2.2.2.2.2 with hne | rfl
    · left; exact fun heq ↦ hne heq.symm
    · right; simp

lemma IsTripartition.mflp_flip {p q α β γ : List A} (hpq : p.length = q.length)
    (h : IsTripartition p q α β γ) :
    mflp p q (flp p q α) (mflp p q α β γ) (flp p q γ) = β := by
  obtain ⟨b, hb⟩ := inPair_iff_exists_pickPair.mp h.1
  have hflip := pickPair_eq_pflp_mflp_sflp hpq hb
  rw [← flp_def, ← h.2.2.1.flp_eq_sflp] at hflip
  exact (mflp_eq_of_tripartition_flip hb hflip.symm (length_flp hpq) (length_mflp hpq)).2

lemma IsTripartition.reverse {p q α β γ : List A} (hpq : p.length = q.length)
    (h : IsTripartition p q α β γ) :
    IsTripartition p.reverse q.reverse γ.reverse β.reverse α.reverse := by
  have hmem : InPair p.reverse q.reverse (γ.reverse ++ β.reverse ++ α.reverse) := by
    have heq : γ.reverse ++ β.reverse ++ α.reverse = (α ++ β ++ γ).reverse := by
      simp [List.append_assoc]
    rw [heq, inPair_reverse]
    exact h.1
  refine ⟨hmem, h.2.2.1.reverse, h.2.1.reverse, ?_, ?_, ?_⟩
  · rw [h.2.2.1.flp_reverse]; exact fun heq ↦ h.2.2.2.2.1 (List.reverse_inj.mp heq)
  · rw [h.2.1.flp_reverse]; exact fun heq ↦ h.2.2.2.1 (List.reverse_inj.mp heq)
  · rw [← mflp_reverse hpq h.1]
    rcases h.2.2.2.2.2 with hne | rfl
    · left; exact fun heq ↦ hne (List.reverse_inj.mp heq)
    · right; simp

lemma isTripartition_reverse_iff {p q α β γ : List A} (hpq : p.length = q.length) :
    IsTripartition p.reverse q.reverse γ.reverse β.reverse α.reverse ↔
      IsTripartition p q α β γ :=
  ⟨fun h ↦ by simpa using h.reverse (by simpa using hpq), IsTripartition.reverse hpq⟩

/-- `(γ₀, β₀, α₀)` is a counterpart witnessing that `(α, β, γ)` is a dual `{p, q}`-tripartition
(`L1158`). -/
def IsDualTripartitionWith (p q α β γ γ₀ β₀ α₀ : List A) : Prop :=
  IsTripartition p q α β γ ∧
  (α₀ = α ∨ α₀ = flp p q α) ∧
  (γ₀ = γ ∨ γ₀ = flp p q γ) ∧
  InPair p q (γ₀ ++ β₀ ++ α₀) ∧
  mflp p q γ₀ β₀ α₀ = mflp p q α β γ ∧
  ((flp p q γ₀ <:+ α ∧ flp p q γ <+: α₀) ∨ (flp p q α <:+ γ₀ ∧ flp p q α₀ <+: γ))

lemma isDualTripartitionWith_def (p q α β γ γ₀ β₀ α₀ : List A) :
    IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ =
      (IsTripartition p q α β γ ∧ (α₀ = α ∨ α₀ = flp p q α) ∧ (γ₀ = γ ∨ γ₀ = flp p q γ) ∧
        InPair p q (γ₀ ++ β₀ ++ α₀) ∧ mflp p q γ₀ β₀ α₀ = mflp p q α β γ ∧
        ((flp p q γ₀ <:+ α ∧ flp p q γ <+: α₀) ∨
          (flp p q α <:+ γ₀ ∧ flp p q α₀ <+: γ))) := rfl

lemma isDualTripartitionWith_iff {p q α β γ γ₀ β₀ α₀ : List A} :
    IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ↔
      IsTripartition p q α β γ ∧ (α₀ = α ∨ α₀ = flp p q α) ∧ (γ₀ = γ ∨ γ₀ = flp p q γ) ∧
        InPair p q (γ₀ ++ β₀ ++ α₀) ∧ mflp p q γ₀ β₀ α₀ = mflp p q α β γ ∧
        ((flp p q γ₀ <:+ α ∧ flp p q γ <+: α₀) ∨
          (flp p q α <:+ γ₀ ∧ flp p q α₀ <+: γ)) := Iff.rfl

/-- `(α, β, γ)` is a dual `{p, q}`-tripartition. -/
def IsDualTripartition (p q α β γ : List A) : Prop :=
  ∃ γ₀ β₀ α₀ : List A, IsDualTripartitionWith p q α β γ γ₀ β₀ α₀

/-- Existence of a dual `{p, q}`-tripartition. -/
def HasDualTripartition (p q : List A) : Prop :=
  ∃ α β γ : List A, IsDualTripartition p q α β γ

lemma isDualTripartition_def (p q α β γ : List A) :
    IsDualTripartition p q α β γ =
      ∃ γ₀ β₀ α₀ : List A, IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ := rfl

lemma hasDualTripartition_def (p q : List A) :
    HasDualTripartition p q = ∃ α β γ : List A, IsDualTripartition p q α β γ := rfl

lemma IsDualTripartitionWith.isTripartition {p q α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) : IsTripartition p q α β γ := h.1

lemma IsDualTripartitionWith.alpha0_twoWay {p q α β γ γ₀ β₀ α₀ : List A}
    (hpq : p.length = q.length) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    IsTwoWayBorder p q α₀ ∧ α₀ ≠ flp p q α₀ ∧ (α = α₀ ∨ α = flp p q α₀) := by
  rcases h.2.1 with rfl | rfl
  · exact ⟨h.1.2.1, h.1.2.2.2.1, Or.inl rfl⟩
  · refine ⟨h.1.2.1.flp_isTwoWayBorder hpq, ?_, Or.inr (h.1.2.1.flp_flp hpq).symm⟩
    intro heq
    rw [h.1.2.1.flp_flp hpq] at heq
    exact h.1.2.2.2.1 heq.symm

lemma IsDualTripartitionWith.gamma0_twoWay {p q α β γ γ₀ β₀ α₀ : List A}
    (hpq : p.length = q.length) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    IsTwoWayBorder p q γ₀ ∧ γ₀ ≠ flp p q γ₀ ∧ (γ = γ₀ ∨ γ = flp p q γ₀) := by
  rcases h.2.2.1 with rfl | rfl
  · exact ⟨h.1.2.2.1, h.1.2.2.2.2.1, Or.inl rfl⟩
  · refine ⟨h.1.2.2.1.flp_isTwoWayBorder hpq, ?_, Or.inr (h.1.2.2.1.flp_flp hpq).symm⟩
    intro heq
    rw [h.1.2.2.1.flp_flp hpq] at heq
    exact h.1.2.2.2.2.1 heq.symm

lemma IsDualTripartitionWith.length_beta0 {p q α β γ γ₀ β₀ α₀ : List A}
    (hpq : p.length = q.length) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    β₀.length = β.length := by
  have h1 := length_mflp (p := p) (q := q) (α := γ₀) (β := β₀) (γ := α₀) hpq
  have h2 := length_mflp (p := p) (q := q) (α := α) (β := β) (γ := γ) hpq
  rw [← h1, h.2.2.2.2.1, h2]

lemma IsDualTripartitionWith.symm {p q α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    IsDualTripartitionWith q p α β γ γ₀ β₀ α₀ := by
  refine ⟨h.1.symm, ?_, ?_, h.2.2.2.1.symm, ?_, ?_⟩
  · simpa [flp_symm] using h.2.1
  · simpa [flp_symm] using h.2.2.1
  · simpa [mflp_symm] using h.2.2.2.2.1
  · simpa [flp_symm] using h.2.2.2.2.2

lemma IsDualTripartition.symm {p q α β γ : List A} (h : IsDualTripartition p q α β γ) :
    IsDualTripartition q p α β γ :=
  let ⟨γ₀, β₀, α₀, hw⟩ := h; ⟨γ₀, β₀, α₀, hw.symm⟩

lemma HasDualTripartition.symm {p q : List A} (h : HasDualTripartition p q) :
    HasDualTripartition q p :=
  let ⟨α, β, γ, hd⟩ := h; ⟨α, β, γ, hd.symm⟩

lemma IsDualTripartitionWith.reverse {p q α β γ γ₀ β₀ α₀ : List A}
    (hpq : p.length = q.length) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    IsDualTripartitionWith p.reverse q.reverse
      γ.reverse β.reverse α.reverse α₀.reverse β₀.reverse γ₀.reverse := by
  have hmem : InPair p.reverse q.reverse (α₀.reverse ++ β₀.reverse ++ γ₀.reverse) := by
    have heq : α₀.reverse ++ β₀.reverse ++ γ₀.reverse = (γ₀ ++ β₀ ++ α₀).reverse := by
      simp [List.append_assoc]
    rw [heq, inPair_reverse]
    exact h.2.2.2.1
  refine ⟨h.1.reverse hpq, ?_, ?_, hmem, ?_, ?_⟩
  · rw [h.1.2.2.1.flp_reverse]
    rcases h.2.2.1 with heq | heq <;> [left; right] <;> simp [heq]
  · rw [h.1.2.1.flp_reverse]
    rcases h.2.1 with heq | heq <;> [left; right] <;> simp [heq]
  · rw [← mflp_reverse hpq h.2.2.2.1, ← mflp_reverse hpq h.1.1, h.2.2.2.2.1]
  · obtain ⟨ha0_two, _, _⟩ := h.alpha0_twoWay hpq
    obtain ⟨hg0_two, _, _⟩ := h.gamma0_twoWay hpq
    rw [h.1.2.1.flp_reverse, h.1.2.2.1.flp_reverse, ha0_two.flp_reverse, hg0_two.flp_reverse]
    rcases h.2.2.2.2.2 with ⟨hg0_s, hg_p⟩ | ⟨ha_s, ha0_p⟩
    · right; refine ⟨List.reverse_suffix.mpr hg_p, List.reverse_prefix.mpr hg0_s⟩
    · left; refine ⟨List.reverse_suffix.mpr ha0_p, List.reverse_prefix.mpr ha_s⟩

lemma isDualTripartitionWith_reverse_iff {p q α β γ γ₀ β₀ α₀ : List A}
    (hpq : p.length = q.length) :
    IsDualTripartitionWith p.reverse q.reverse
        γ.reverse β.reverse α.reverse α₀.reverse β₀.reverse γ₀.reverse ↔
      IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ :=
  ⟨fun h ↦ by simpa using h.reverse (by simpa using hpq), IsDualTripartitionWith.reverse hpq⟩

lemma isDualTripartition_reverse_iff {p q α β γ : List A} (hpq : p.length = q.length) :
    IsDualTripartition p.reverse q.reverse γ.reverse β.reverse α.reverse ↔
      IsDualTripartition p q α β γ := by
  constructor
  · rintro ⟨a0r, b0r, g0r, h⟩
    have h' := h.reverse (by simpa using hpq)
    simp only [List.reverse_reverse] at h'
    exact ⟨g0r.reverse, b0r.reverse, a0r.reverse, h'⟩
  · rintro ⟨γ₀, β₀, α₀, h⟩
    exact ⟨α₀.reverse, β₀.reverse, γ₀.reverse, h.reverse hpq⟩

lemma hasDualTripartition_reverse_iff {p q : List A} (hpq : p.length = q.length) :
    HasDualTripartition p.reverse q.reverse ↔ HasDualTripartition p q := by
  constructor
  · rintro ⟨gr, br, ar, h⟩
    have h' : IsDualTripartition p.reverse q.reverse
        gr.reverse.reverse br.reverse.reverse ar.reverse.reverse := by simpa using h
    exact ⟨ar.reverse, br.reverse, gr.reverse, (isDualTripartition_reverse_iff hpq).mp h'⟩
  · rintro ⟨α, β, γ, h⟩
    exact ⟨γ.reverse, β.reverse, α.reverse, (isDualTripartition_reverse_iff hpq).mpr h⟩

private lemma counterpart_beta0_case1 {p q α β γ γ₀ β₀ α₀ : List A}
    (hc : IsCompatible p q) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀)
    (hg0_suf : flp p q γ₀ <:+ α) (hg_pre : flp p q γ <+: α₀) :
    β₀ ≠ mflp p q γ₀ β₀ α₀ ∨ β₀ = [] := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨ha0_two, _, _⟩ := h.alpha0_twoWay hpq
  obtain ⟨hg0_two, _, _⟩ := h.gamma0_twoWay hpq
  have hbeta0_len : β₀.length = β.length := h.length_beta0 hpq
  by_cases hbn : β = []
  · right; exact List.length_eq_zero_iff.mp (hbeta0_len.trans (by simp [hbn]))
  · left
    intro heq
    obtain ⟨bt_abg, hbt_abg⟩ := inPair_iff_exists_pickPair.mp h.1.1
    obtain ⟨bt_cba, hbt_cba⟩ := inPair_iff_exists_pickPair.mp h.2.2.2.1
    have hflp_abg := pickPair_eq_pflp_mflp_sflp hpq hbt_abg
    rw [← flp_def, ← h.1.2.2.1.flp_eq_sflp] at hflp_abg
    have hflp_cba := pickPair_eq_pflp_mflp_sflp hpq hbt_cba
    rw [← flp_def, ← ha0_two.flp_eq_sflp] at hflp_cba
    let b := γ₀ ++ mflp p q α β γ ++ flp p q γ
    have hb_eq : b = γ₀ ++ β₀ ++ flp p q γ := by
      simp [b, ← h.2.2.2.2.1, ← heq]
    have hg0_suf_flp : γ₀ <:+ flp p q α := by
      obtain ⟨hsuf_a, _⟩ := isAnyBorder_iff_suffix_and_prefix.mp h.1.2.1.1
      obtain ⟨bs, hbs⟩ : ∃ bs : Bool, α <:+ pickPair p q bs := by
        rcases hsuf_a with hp | hq
        · exact ⟨false, hp⟩
        · exact ⟨true, hq⟩
      have hflp_a : flp p q α <:+ pickPair p q (!bs) := h.1.2.1.flp_isSuffix_pickPair hbs
      have hg0_suf2 : flp p q γ₀ <:+ pickPair p q bs := hg0_suf.trans hbs
      have hg0_flp : γ₀ <:+ pickPair p q (!bs) := by
        have ht := (hg0_two.flp_isTwoWayBorder hpq).flp_isSuffix_pickPair hg0_suf2
        rwa [hg0_two.flp_flp hpq] at ht
      have hlen_le : γ₀.length ≤ (flp p q α).length := by
        have := hg0_suf.length_le; rw [length_flp hpq] at *; exact this
      exact isSuffix_of_le hg0_flp hflp_a hlen_le
    have hb_suf : b <:+ pickPair p q (!bt_abg) := by
      rw [hflp_abg]
      rcases hg0_suf_flp with ⟨l, hl⟩
      refine ⟨l, ?_⟩
      dsimp only [b]
      rw [← hl, List.append_assoc, List.append_assoc, List.append_assoc]
    have hb_pre : b <+: pickPair p q bt_cba := by
      rw [hb_eq, ← hbt_cba]
      rcases hg_pre with ⟨r, hr⟩
      exact ⟨r, by rw [← hr, List.append_assoc, List.append_assoc]⟩
    have hb_b : IsAnyBorder p q b := by
      refine isAnyBorder_iff_exists_pickPair.mpr ⟨!bt_abg, bt_cba, hb_suf, hb_pre⟩
    have hb_two : IsTwoWayBorder p q b := hc.isTwoWayBorder hb_b
    have hpflp_b : pflp p q b =
        flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ (flp p q α₀).take γ.length := by
      rw [pflp_of_isPrefix_pickPair hb_pre, hflp_cba]
      have hblen : b.length = γ₀.length + β₀.length + γ.length := by
        dsimp only [b]
        simp only [List.length_append, length_mflp hpq, hbeta0_len, length_flp hpq]
      have hlen_l : (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀).length = γ₀.length + β₀.length := by
        simp only [List.length_append, length_flp hpq, length_mflp hpq]
      rw [hblen, List.take_append,
        List.take_of_length_le (by rw [hlen_l]; omega), hlen_l,
        show γ₀.length + β₀.length + γ.length - (γ₀.length + β₀.length) = γ.length by omega,
        List.append_assoc]
    have hsflp_b : sflp p q b = flp p q γ₀ ++ β ++ γ := by
      have hbb : (!(!bt_abg)) = bt_abg := by cases bt_abg <;> rfl
      rw [sflp_of_isSuffix_pickPair hb_suf, hbb, ← hbt_abg]
      have hblen : b.length = γ₀.length + β.length + γ.length := by
        dsimp only [b]
        simp only [List.length_append, length_mflp hpq, length_flp hpq]
      have hle_ga : γ₀.length ≤ α.length := by
        have := hg0_suf.length_le; rw [length_flp hpq] at this; exact this
      have hsub : (α ++ β ++ γ).length - b.length = α.length - γ₀.length := by
        simp only [List.length_append, hblen]; omega
      have hfg0_eq : α.drop (α.length - γ₀.length) = flp p q γ₀ := by
        have := List.suffix_iff_eq_drop.mp hg0_suf
        rw [length_flp hpq] at this; exact this.symm
      rw [hsub, List.append_assoc, List.drop_append_of_le_length (by omega), hfg0_eq,
        List.append_assoc]
    have heq_all := hpflp_b.symm.trans (hb_two.2.trans hsflp_b)
    rw [List.append_assoc, List.append_assoc] at heq_all
    have heq_mid := List.append_cancel_left heq_all
    have htk := congrArg (List.take β.length) heq_mid
    rw [List.take_left' (by rw [length_mflp hpq, hbeta0_len]), List.take_left' rfl] at htk
    have hcontra : β = mflp p q α β γ := htk.symm.trans h.2.2.2.2.1
    rcases h.1.2.2.2.2.2 with hne | rfl
    · exact hne hcontra
    · exact hbn rfl

/-- Lemma `lem-counterpartIsDualpqbridge`: if `(γ₀, β₀, α₀)` is a counterpart of the dual
tripartition `(α, β, γ)` and `{p, q}` is compatible, then `(γ₀, β₀, α₀)` is itself a dual
`{p, q}`-tripartition with counterpart `(α, β, γ)`. -/
theorem IsDualTripartitionWith.counterpart {p q α β γ γ₀ β₀ α₀ : List A}
    (hc : IsCompatible p q) (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    IsDualTripartitionWith p q γ₀ β₀ α₀ α β γ := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨ha0_two, ha0_ne, ha_in⟩ := h.alpha0_twoWay hpq
  obtain ⟨hg0_two, hg0_ne, hg_in⟩ := h.gamma0_twoWay hpq
  have hcond : (flp p q α <:+ γ₀ ∧ flp p q α₀ <+: γ) ∨
      (flp p q γ₀ <:+ α ∧ flp p q γ <+: α₀) := h.2.2.2.2.2.symm
  have hbeta0 : β₀ ≠ mflp p q γ₀ β₀ α₀ ∨ β₀ = [] := by
    rcases h.2.2.2.2.2 with ⟨hg0_suf, hg_pre⟩ | ⟨ha_suf, ha0_pre⟩
    · exact counterpart_beta0_case1 hc h hg0_suf hg_pre
    · have hrev := h.reverse hpq
      have hres := counterpart_beta0_case1 hc.reverse hrev
        (by rw [ha0_two.flp_reverse]; exact List.reverse_suffix.mpr ha0_pre)
        (by rw [h.1.2.1.flp_reverse]; exact List.reverse_prefix.mpr ha_suf)
      rw [← mflp_reverse hpq h.2.2.2.1] at hres
      rcases hres with hne | hnil
      · left; exact fun heq ↦ hne (congrArg List.reverse heq)
      · right; exact List.reverse_eq_nil_iff.mp hnil
  refine ⟨⟨h.2.2.2.1, hg0_two, ha0_two, hg0_ne, ha0_ne, hbeta0⟩,
    hg_in, ha_in, h.1.1, h.2.2.2.2.1.symm, hcond⟩

private lemma append3_eq_inj {a₁ b₁ c₁ a₂ b₂ c₂ : List A}
    (ha : a₁.length = a₂.length) (hb : b₁.length = b₂.length)
    (h : a₁ ++ b₁ ++ c₁ = a₂ ++ b₂ ++ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := List.append_inj (by simpa [List.append_assoc] using h) ha
  have h2 := List.append_inj h1.2 hb
  exact ⟨h1.1, h2.1, h2.2⟩

/-- Counterpart uniqueness (`L1171`, nonempty `β`): when `{p, q}` is compatible and `β ≠ []`,
a dual `{p, q}`-tripartition `(α, β, γ)` has a unique counterpart `(γ₀, β₀, α₀)`. -/
theorem IsDualTripartitionWith.eq_of_beta_ne_nil {p q α β γ γ₀ β₀ α₀ γ₁ β₁ α₁ : List A}
    (hc : IsCompatible p q) (hbn : β ≠ [])
    (h₀ : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀)
    (h₁ : IsDualTripartitionWith p q α β γ γ₁ β₁ α₁) :
    γ₀ = γ₁ ∧ β₀ = β₁ ∧ α₀ = α₁ := by
  have hpq : p.length = q.length := hc.length_eq
  have hg_len : γ₀.length = γ₁.length := by
    rcases h₀.2.2.1 with rfl | rfl <;> rcases h₁.2.2.1 with rfl | rfl <;> simp [length_flp hpq]
  have hb_len : β₀.length = β₁.length := (h₀.length_beta0 hpq).trans (h₁.length_beta0 hpq).symm
  obtain ⟨b₀, hb₀⟩ := inPair_iff_exists_pickPair.mp h₀.2.2.2.1
  obtain ⟨b₁, hb₁⟩ := inPair_iff_exists_pickPair.mp h₁.2.2.2.1
  by_cases hbeq : b₀ = b₁
  · subst hbeq
    exact append3_eq_inj hg_len hb_len (hb₀.trans hb₁.symm)
  · exfalso
    have hb1_eq : b₁ = !b₀ := by cases b₀ <;> cases b₁ <;> simp at hbeq ⊢
    rw [hb1_eq] at hb₁
    have hflip := pickPair_eq_pflp_mflp_sflp hpq hb₀
    rw [← hb₁] at hflip
    have hbm := (append3_eq_inj (hg_len.symm.trans (length_pflp hpq).symm)
      (hb_len.symm.trans (length_mflp hpq).symm) hflip).2.1
    have hc1 := h₁.counterpart hc
    have hm_eq : β₁ = mflp p q γ₁ β₁ α₁ :=
      hbm.trans (h₀.2.2.2.2.1.trans h₁.2.2.2.2.1.symm)
    rcases hc1.1.2.2.2.2.2 with hne | hnil
    · exact hne hm_eq
    · apply hbn
      have h0 : β.length = 0 := by rw [← h₁.length_beta0 hpq, hnil, List.length_nil]
      exact List.length_eq_zero_iff.mp h0

/-- Remark (`L1174`): if `(γ₀, β₀, α₀)` is a counterpart of `(α, β, γ)` with `β ≠ β₀`, then
`(flp p q α, mflp p q α β γ, flp p q γ)` is not a dual `{p, q}`-tripartition when `β ≠ []`. -/
theorem IsDualTripartitionWith.not_flip_isDualTripartition_of_ne {p q α β γ γ₀ β₀ α₀ : List A}
    (hc : IsCompatible p q) (hbn : β ≠ []) (hne : β ≠ β₀)
    (h : IsDualTripartitionWith p q α β γ γ₀ β₀ α₀) :
    ¬ IsDualTripartition p q (flp p q α) (mflp p q α β γ) (flp p q γ) := by
  rintro ⟨γ₁, β₁, α₁, h₁⟩
  have hpq : p.length = q.length := hc.length_eq
  have hm_flip : mflp p q (flp p q α) (mflp p q α β γ) (flp p q γ) = β :=
    h.1.mflp_flip hpq
  obtain ⟨bt₁, hbt₁⟩ := inPair_iff_exists_pickPair.mp h₁.2.2.2.1
  obtain ⟨bt₀, hbt₀⟩ := inPair_iff_exists_pickPair.mp h.2.2.2.1
  have hg_eq : γ₁.length = γ₀.length := by
    have h1 : γ₁.length = γ.length := by
      rcases h₁.2.2.1 with heq | heq <;> rw [heq] <;> simp [length_flp hpq]
    have h0 : γ₀.length = γ.length := by
      rcases h.2.2.1 with rfl | rfl <;> simp [length_flp hpq]
    exact h1.trans h0.symm
  have hb_eq : β₁.length = β₀.length := by
    rw [h₁.length_beta0 hpq, length_mflp hpq, h.length_beta0 hpq]
  by_cases hbeq : bt₁ = bt₀
  · rw [← hbeq] at hbt₀
    obtain ⟨hg, hb, ha⟩ := append3_eq_inj hg_eq hb_eq (hbt₁.trans hbt₀.symm)
    have hm_eq : mflp p q γ₀ β₀ α₀ = mflp p q (flp p q α) (mflp p q α β γ) (flp p q γ) := by
      rw [← hg, ← hb, ← ha, h₁.2.2.2.2.1]
    have hcontra : β = mflp p q α β γ :=
      hm_flip.symm.trans (hm_eq.symm.trans h.2.2.2.2.1)
    rcases h.1.2.2.2.2.2 with hne' | hnil
    · exact hne' hcontra
    · exact hbn hnil
  · have hbt_ne : bt₁ = !bt₀ := by cases bt₁ <;> cases bt₀ <;> simp at hbeq ⊢
    rw [hbt_ne] at hbt₁
    obtain ⟨_, hm2⟩ := mflp_eq_of_tripartition_flip hbt₀ hbt₁ hg_eq hb_eq
    have heq_b : β = β₀ := by rw [← hm_flip, ← h₁.2.2.2.2.1, hm2]
    exact hne heq_b

end Tripartitions

section BridgesAndTunnels

variable {A : Type*}

lemma IsSufSeq.flp_suffix_flip_of_isPrefix {p q v : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y)
    (hv_pre : v <+: p ∨ v <+: q) (hv_suf : v <:+ Y.flatten) :
    flp p q v <:+ (flipSufSeq p q Y).flatten :=
  (hY.mutation hc hv_pre hv_suf).2.2.1 _ (isMutation_refl _ _ _)

lemma IsSufSeq.isTwoWayBorder_of_isPrefix_suffix {p q v : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y)
    (hv_pre : v <+: p ∨ v <+: q) (hv_suf : v <:+ Y.flatten) :
    IsTwoWayBorder p q v :=
  hc.isTwoWayBorder (hY.mutation hc hv_pre hv_suf).1

lemma IsSufSeq.flp_suffix_iff {p q v : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) (hv : IsTwoWayBorder p q v) :
    v <:+ (flipSufSeq p q Y).flatten ↔ flp p q v <:+ Y.flatten := by
  have hpq := hc.length_eq
  constructor
  · intro hv_suf
    have hpre : v <+: p ∨ v <+: q := (isAnyBorder_iff_suffix_and_prefix.mp hv.1).2
    have h := (hY.flip hc).flp_suffix_flip_of_isPrefix hc hpre hv_suf
    rwa [hY.flipSufSeq_flipSufSeq] at h
  · intro hfv_suf
    have hpre : flp p q v <+: p ∨ flp p q v <+: q :=
      (isAnyBorder_iff_suffix_and_prefix.mp (hv.flp_isTwoWayBorder hpq).1).2
    have h := hY.flp_suffix_flip_of_isPrefix hc hpre hfv_suf
    rwa [hv.flp_flp hpq] at h

lemma IsPreSeq.flp_prefix_flip_of_isSuffix {p q v : List A} {Z : List (List A)}
    (hc : IsCompatible p q) (hZ : IsPreSeq p q Z)
    (hv_suf : v <:+ p ∨ v <:+ q) (hv_pre : v <+: Z.flatten) :
    flp p q v <+: (flipPreSeq p q Z).flatten :=
  (hZ.mutation hc hv_suf hv_pre).2.2.1 _ (isMutationPre_refl _ _ _)

lemma IsPreSeq.isTwoWayBorder_of_isSuffix_prefix {p q v : List A} {Z : List (List A)}
    (hc : IsCompatible p q) (hZ : IsPreSeq p q Z)
    (hv_suf : v <:+ p ∨ v <:+ q) (hv_pre : v <+: Z.flatten) :
    IsTwoWayBorder p q v :=
  hc.isTwoWayBorder (hZ.mutation hc hv_suf hv_pre).1

lemma IsPreSeq.flp_prefix_iff {p q v : List A} {Z : List (List A)}
    (hc : IsCompatible p q) (hZ : IsPreSeq p q Z) (hv : IsTwoWayBorder p q v) :
    v <+: (flipPreSeq p q Z).flatten ↔ flp p q v <+: Z.flatten := by
  have hY : IsSufSeq p.reverse q.reverse (revWordSeq Z) := isPreSeq_iff_isSufSeq_reverse.mp hZ
  have h := hY.flp_suffix_iff hc.reverse hv.reverse
  rw [hv.flp_reverse, ← revWordSeq_flipPreSeq, flatten_revWordSeq, flatten_revWordSeq,
    List.reverse_suffix, List.reverse_suffix] at h
  exact h

/-- `(α, β, γ)` is a bridge from suffix sequence `Y` to prefix sequence `Z` (`L1184`). -/
def IsBridge (p q : List A) (Y Z : List (List A)) (α β γ : List A) : Prop :=
  IsSufSeq p q Y ∧
  IsPreSeq p q Z ∧
  IsTripartition p q α β γ ∧
  flp p q α <:+ Y.flatten ∧
  flp p q γ <+: Z.flatten

lemma isBridge_def (p q : List A) (Y Z : List (List A)) (α β γ : List A) :
    IsBridge p q Y Z α β γ =
      (IsSufSeq p q Y ∧ IsPreSeq p q Z ∧ IsTripartition p q α β γ ∧
        flp p q α <:+ Y.flatten ∧ flp p q γ <+: Z.flatten) := rfl

@[simp, grind =] lemma isBridge_iff {p q : List A} {Y Z : List (List A)} {α β γ : List A} :
    IsBridge p q Y Z α β γ ↔
      IsSufSeq p q Y ∧ IsPreSeq p q Z ∧ IsTripartition p q α β γ ∧
        flp p q α <:+ Y.flatten ∧ flp p q γ <+: Z.flatten := Iff.rfl

lemma IsBridge.isSufSeq {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsBridge p q Y Z α β γ) : IsSufSeq p q Y := h.1

lemma IsBridge.isPreSeq {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsBridge p q Y Z α β γ) : IsPreSeq p q Z := h.2.1

lemma IsBridge.isTripartition {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsBridge p q Y Z α β γ) : IsTripartition p q α β γ := h.2.2.1

lemma IsBridge.symm {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsBridge p q Y Z α β γ) : IsBridge q p Y Z α β γ := by
  refine ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, ?_, ?_⟩
  · simpa [flp_symm] using h.2.2.2.1
  · simpa [flp_symm] using h.2.2.2.2

lemma IsBridge.reverse {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsBridge p q Y Z α β γ) :
    IsBridge p.reverse q.reverse (revWordSeq Z) (revWordSeq Y) γ.reverse β.reverse α.reverse := by
  have hpq := h.1.1
  refine ⟨isPreSeq_iff_isSufSeq_reverse.mp h.2.1, isPreSeq_iff_isSufSeq_reverse.mpr (by
      simpa using h.1), h.2.2.1.reverse hpq, ?_, ?_⟩
  · rw [h.2.2.1.2.2.1.flp_reverse, flatten_revWordSeq]
    exact List.reverse_suffix.mpr h.2.2.2.2
  · rw [h.2.2.1.2.1.flp_reverse, flatten_revWordSeq]
    exact List.reverse_prefix.mpr h.2.2.2.1

lemma isBridge_reverse_iff {p q : List A} {Y Z : List (List A)} {α β γ : List A} :
    IsBridge p.reverse q.reverse (revWordSeq Z) (revWordSeq Y) γ.reverse β.reverse α.reverse ↔
      IsBridge p q Y Z α β γ :=
  ⟨fun h ↦ by simpa using h.reverse, IsBridge.reverse⟩

lemma IsBridge.alpha_suffix_flip {p q : List A} (hc : IsCompatible p q) {Y Z : List (List A)}
    {α β γ : List A} (h : IsBridge p q Y Z α β γ) :
    α <:+ (flipSufSeq p q Y).flatten :=
  (h.1.flp_suffix_iff hc h.2.2.1.2.1).mpr h.2.2.2.1

lemma IsBridge.gamma_prefix_flip {p q : List A} (hc : IsCompatible p q) {Y Z : List (List A)}
    {α β γ : List A} (h : IsBridge p q Y Z α β γ) :
    γ <+: (flipPreSeq p q Z).flatten :=
  (h.2.1.flp_prefix_iff hc h.2.2.1.2.2.1).mpr h.2.2.2.2

/-- Part (a) of `lem-BridgeAfterFlip`: flipping a bridge `(α, β, γ)` from `Y` to `Z` gives a
bridge `(flp p q α, mflp p q α β γ, flp p q γ)` from `Y'` to `Z'`. -/
lemma IsBridge.flip {p q : List A} (hc : IsCompatible p q) {Y Z : List (List A)}
    {α β γ : List A} (h : IsBridge p q Y Z α β γ) :
    IsBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) (flp p q α) (mflp p q α β γ) (flp p q γ) :=
  ⟨h.1.flip hc, h.2.1.flip hc, h.2.2.1.flip hc.length_eq,
    by rw [h.2.2.1.2.1.flp_flp hc.length_eq]; exact h.alpha_suffix_flip hc,
    by rw [h.2.2.1.2.2.1.flp_flp hc.length_eq]; exact h.gamma_prefix_flip hc⟩

/-- `(γ₀, β₀, α₀)` witnesses that `(α, β, γ)` is a dual bridge from `Y` to `Z` (`L1190`). -/
def IsDualBridgeWith (p q : List A) (Y Z : List (List A))
    (α β γ γ₀ β₀ α₀ : List A) : Prop :=
  IsBridge p q Y Z α β γ ∧
  IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧
  IsBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) γ₀ β₀ α₀

/-- `(α, β, γ)` is a dual bridge from `Y` to `Z`. -/
def IsDualBridge (p q : List A) (Y Z : List (List A)) (α β γ : List A) : Prop :=
  ∃ γ₀ β₀ α₀ : List A, IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀

lemma isDualBridgeWith_def (p q : List A) (Y Z : List (List A)) (α β γ γ₀ β₀ α₀ : List A) :
    IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ =
      (IsBridge p q Y Z α β γ ∧ IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧
        IsBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) γ₀ β₀ α₀) := rfl

lemma isDualBridge_def (p q : List A) (Y Z : List (List A)) (α β γ : List A) :
    IsDualBridge p q Y Z α β γ =
      ∃ γ₀ β₀ α₀ : List A, IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ := rfl

lemma IsDualBridgeWith.isBridge {p q : List A} {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) : IsBridge p q Y Z α β γ := h.1

lemma IsDualBridgeWith.isDualBridge {p q : List A} {Y Z : List (List A)}
    {α β γ γ₀ β₀ α₀ : List A} (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    IsDualBridge p q Y Z α β γ := ⟨γ₀, β₀, α₀, h⟩

lemma IsDualBridgeWith.symm {p q : List A} {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    IsDualBridgeWith q p Y Z α β γ γ₀ β₀ α₀ := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  simpa [flipSufSeq_symm, flipPreSeq_symm] using h.2.2.symm

lemma IsDualBridge.symm {p q : List A} {Y Z : List (List A)} {α β γ : List A}
    (h : IsDualBridge p q Y Z α β γ) : IsDualBridge q p Y Z α β γ :=
  let ⟨γ₀, β₀, α₀, hw⟩ := h; ⟨γ₀, β₀, α₀, hw.symm⟩

lemma IsDualBridgeWith.reverse {p q : List A} {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    IsDualBridgeWith p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
      γ.reverse β.reverse α.reverse α₀.reverse β₀.reverse γ₀.reverse := by
  refine ⟨h.1.reverse, h.2.1.reverse h.1.1.1, ?_⟩
  rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq]
  exact h.2.2.reverse

lemma isDualBridgeWith_reverse_iff {p q : List A} {Y Z : List (List A)}
    {α β γ γ₀ β₀ α₀ : List A} :
    IsDualBridgeWith p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
        γ.reverse β.reverse α.reverse α₀.reverse β₀.reverse γ₀.reverse ↔
      IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ :=
  ⟨fun h ↦ by simpa using h.reverse, IsDualBridgeWith.reverse⟩

lemma isDualBridge_reverse_iff {p q : List A} {Y Z : List (List A)} {α β γ : List A} :
    IsDualBridge p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
        γ.reverse β.reverse α.reverse ↔
      IsDualBridge p q Y Z α β γ := by
  constructor
  · rintro ⟨a0r, b0r, g0r, h⟩
    have h' := h.reverse
    simp only [revWordSeq_revWordSeq, List.reverse_reverse] at h'
    exact ⟨g0r.reverse, b0r.reverse, a0r.reverse, h'⟩
  · rintro ⟨γ₀, β₀, α₀, h⟩
    exact ⟨α₀.reverse, β₀.reverse, γ₀.reverse, h.reverse⟩

/-- Part (b) of `lem-BridgeAfterFlip`: the counterpart `(γ₀, β₀, α₀)` of a dual bridge
`(α, β, γ)` from `Y` to `Z` is a dual bridge from `Y'` to `Z'` with counterpart `(α, β, γ)`. -/
theorem IsDualBridgeWith.counterpart {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    IsDualBridgeWith p q (flipSufSeq p q Y) (flipPreSeq p q Z) γ₀ β₀ α₀ α β γ :=
  ⟨h.2.2, h.2.1.counterpart hc,
    by rw [h.1.1.flipSufSeq_flipSufSeq, h.1.2.1.flipPreSeq_flipPreSeq]; exact h.1⟩

/-- `(α, β, γ)` with counterpart `(γ₀, β₀, α₀)` forms a tunnel from `z` to `y` (`L4897`). -/
def IsTunnelWith (p q z y α β γ γ₀ β₀ α₀ : List A) : Prop :=
  (y <:+ p ∨ y <:+ q) ∧
  (z <+: p ∨ z <+: q) ∧
  IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧
  z = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ∧
  y = mflp p q α β γ ++ flp p q γ

/-- Existence of a tunnel from `z` to `y`. -/
def IsTunnel (p q z y : List A) : Prop :=
  ∃ α β γ γ₀ β₀ α₀ : List A, IsTunnelWith p q z y α β γ γ₀ β₀ α₀

lemma isTunnelWith_def (p q z y α β γ γ₀ β₀ α₀ : List A) :
    IsTunnelWith p q z y α β γ γ₀ β₀ α₀ =
      ((y <:+ p ∨ y <:+ q) ∧ (z <+: p ∨ z <+: q) ∧
        IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧
        z = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ∧ y = mflp p q α β γ ++ flp p q γ) := rfl

lemma isTunnel_def (p q z y : List A) :
    IsTunnel p q z y =
      ∃ α β γ γ₀ β₀ α₀ : List A, IsTunnelWith p q z y α β γ γ₀ β₀ α₀ := rfl

lemma IsTunnel.symm {p q z y : List A} (h : IsTunnel p q z y) : IsTunnel q p z y := by
  rcases h with ⟨α, β, γ, γ₀, β₀, α₀, hy, hz, hdual, hz_eq, hy_eq⟩
  exact ⟨α, β, γ, γ₀, β₀, α₀, hy.symm, hz.symm, hdual.symm,
    by simpa [flp_symm, mflp_symm] using hz_eq, by simpa [flp_symm, mflp_symm] using hy_eq⟩

lemma IsTunnel.reverse {p q z y : List A} (hc : IsCompatible p q) (h : IsTunnel p q z y) :
    IsTunnel p.reverse q.reverse y.reverse z.reverse := by
  have hpq := hc.length_eq
  rcases h with ⟨α, β, γ, γ₀, β₀, α₀, hy, hz, hdual, hz_eq, hy_eq⟩
  have hc_dual := hdual.counterpart hc
  have hrev_dual := hc_dual.reverse hpq
  refine ⟨α₀.reverse, β₀.reverse, γ₀.reverse, γ.reverse, β.reverse, α.reverse, ?_, ?_, hrev_dual,
    ?_, ?_⟩
  · simpa [List.reverse_suffix] using hz
  · simpa [List.reverse_prefix] using hy
  · rw [hy_eq, List.reverse_append, hdual.1.2.2.1.flp_reverse, ← mflp_reverse hpq hdual.1.1]
  · rw [hz_eq, List.reverse_append, ← mflp_reverse hpq hdual.2.2.2.1,
      (hdual.gamma0_twoWay hpq).1.flp_reverse]

lemma isTunnel_reverse_iff {p q z y : List A} (hc : IsCompatible p q) :
    IsTunnel p.reverse q.reverse y.reverse z.reverse ↔ IsTunnel p q z y :=
  ⟨fun h ↦ by simpa using h.reverse hc.reverse, IsTunnel.reverse hc⟩

end BridgesAndTunnels

section CappedAndBlocked

variable {A : Type*}

/-- Suffix sequence `Y` positioned at `[b, e)` inside `Ω` is capped (`L968`): it does not
intersect any tight `{p, q}`-affix sequence ending strictly after `e`. -/
def IsCappedSufSeq (p q Ω : List A) (Y : List (List A)) (b e : ℕ) : Prop :=
  IsSufSeqAt p q Ω Y b e ∧
  ∀ isPre R bR eR, IsTightAffixSeqAt p q Ω isPre R bR eR → SliceIntersect b e bR eR → eR ≤ e

/-- Prefix sequence `Z` positioned at `[b, e)` inside `Ω` is capped (`L968`): it does not
intersect any tight `{p, q}`-affix sequence starting strictly before `b`. -/
def IsCappedPreSeq (p q Ω : List A) (Z : List (List A)) (b e : ℕ) : Prop :=
  IsPreSeqAt p q Ω Z b e ∧
  ∀ isPre R bR eR, IsTightAffixSeqAt p q Ω isPre R bR eR → SliceIntersect b e bR eR → b ≤ bR

lemma isCappedSufSeq_def (p q Ω : List A) (Y : List (List A)) (b e : ℕ) :
    IsCappedSufSeq p q Ω Y b e =
      (IsSufSeqAt p q Ω Y b e ∧
        ∀ isPre R bR eR, IsTightAffixSeqAt p q Ω isPre R bR eR →
          SliceIntersect b e bR eR → eR ≤ e) := rfl

lemma isCappedPreSeq_def (p q Ω : List A) (Z : List (List A)) (b e : ℕ) :
    IsCappedPreSeq p q Ω Z b e =
      (IsPreSeqAt p q Ω Z b e ∧
        ∀ isPre R bR eR, IsTightAffixSeqAt p q Ω isPre R bR eR →
          SliceIntersect b e bR eR → b ≤ bR) := rfl

lemma IsCappedSufSeq.symm {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (h : IsCappedSufSeq p q Ω Y b e) : IsCappedSufSeq q p Ω Y b e :=
  ⟨⟨h.1.1.symm, h.1.2⟩,
    fun isPre R bR eR hR hinter ↦ h.2 isPre R bR eR ⟨hR.1.symm, hR.2⟩ hinter⟩

lemma IsCappedPreSeq.symm {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (h : IsCappedPreSeq p q Ω Z b e) : IsCappedPreSeq q p Ω Z b e :=
  ⟨⟨h.1.1.symm, h.1.2⟩,
    fun isPre R bR eR hR hinter ↦ h.2 isPre R bR eR ⟨hR.1.symm, hR.2⟩ hinter⟩

lemma isCappedPreSeq_reverse_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsCappedSufSeq p.reverse q.reverse Ω.reverse (revWordSeq Z)
        (Ω.length - e) (Ω.length - b) ↔
      IsCappedPreSeq p q Ω Z b e := by
  rw [isCappedSufSeq_def, isCappedPreSeq_def, isPreSeqAt_reverse_iff hbe he]
  refine and_congr Iff.rfl ⟨fun h isPre R bR eR hR hinter ↦ ?_,
      fun h isPre R bR eR hR hinter ↦ ?_⟩
  · have hbR : bR ≤ eR := hR.2.1
    have heR : eR ≤ Ω.length := hR.2.2.1
    have hR' := (isTightAffixSeqAt_reverse_iff hbR heR).mpr hR
    have hinter' : SliceIntersect (Ω.length - e) (Ω.length - b) (Ω.length - eR) (Ω.length - bR) :=
      by rw [sliceIntersect_iff] at hinter ⊢; omega
    have hle := h (!isPre) (revWordSeq R) (Ω.length - eR) (Ω.length - bR) hR' hinter'
    omega
  · have hbR : bR ≤ eR := hR.2.1
    have heR : eR ≤ Ω.length := by simpa using hR.2.2.1
    have hR' : IsTightAffixSeqAt p q Ω (!isPre) (revWordSeq R) (Ω.length - eR) (Ω.length - bR) := by
      have hr := (isTightAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := Ω.reverse)
        hbR hR.2.2.1).mpr hR
      simpa using hr
    have hinter' : SliceIntersect b e (Ω.length - eR) (Ω.length - bR) := by
      rw [sliceIntersect_iff] at hinter ⊢; omega
    have hle := h (!isPre) (revWordSeq R) (Ω.length - eR) (Ω.length - bR) hR' hinter'
    omega

private lemma rev_dual_of_pre_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (P : List A → List A → List A → List (List A) → ℕ → ℕ → Prop)
    (Q : List A → List A → List A → List (List A) → ℕ → ℕ → Prop)
    (h : ∀ p' q' Ω' : List A, ∀ Z' : List (List A), ∀ b' e' : ℕ,
      b' ≤ e' → e' ≤ Ω'.length →
      (P p'.reverse q'.reverse Ω'.reverse (revWordSeq Z') (Ω'.length - e') (Ω'.length - b') ↔
        Q p' q' Ω' Z' b' e'))
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    Q p.reverse q.reverse Ω.reverse (revWordSeq Y) (Ω.length - e) (Ω.length - b) ↔
      P p q Ω Y b e := by
  have hr := h p.reverse q.reverse Ω.reverse (revWordSeq Y) (Ω.length - e) (Ω.length - b)
    (by omega) (by simp)
  simp only [List.reverse_reverse, revWordSeq_revWordSeq, List.length_reverse,
    show Ω.length - (Ω.length - b) = b by omega,
    show Ω.length - (Ω.length - e) = e by omega] at hr
  exact hr.symm

lemma isCappedSufSeq_reverse_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsCappedPreSeq p.reverse q.reverse Ω.reverse (revWordSeq Y)
        (Ω.length - e) (Ω.length - b) ↔
      IsCappedSufSeq p q Ω Y b e :=
  rev_dual_of_pre_iff IsCappedSufSeq IsCappedPreSeq
    (fun p' q' Ω' Z' b' e' ↦ isCappedPreSeq_reverse_iff (p := p') (q := q') (Ω := Ω') (Z := Z')
      (b := b') (e := e')) hbe he

/-- Suffix sequence `Y` at `[b, e)` inside `Ω` is extendable (`L5583`). -/
def IsExtendableSufSeq (p q Ω : List A) (Y : List (List A)) (b e : ℕ) : Prop :=
  IsSufSeqAt p q Ω Y b e ∧ ∃ w e', IsSliceAt Ω w e e' ∧ IsSufSeq p q (Y ++ [w])

/-- Prefix sequence `Z` at `[b, e)` inside `Ω` is extendable (`L5583`). -/
def IsExtendablePreSeq (p q Ω : List A) (Z : List (List A)) (b e : ℕ) : Prop :=
  IsPreSeqAt p q Ω Z b e ∧ ∃ w b', IsSliceAt Ω w b' b ∧ IsPreSeq p q (w :: Z)

lemma isExtendableSufSeq_def (p q Ω : List A) (Y : List (List A)) (b e : ℕ) :
    IsExtendableSufSeq p q Ω Y b e =
      (IsSufSeqAt p q Ω Y b e ∧ ∃ w e', IsSliceAt Ω w e e' ∧ IsSufSeq p q (Y ++ [w])) := rfl

lemma isExtendablePreSeq_def (p q Ω : List A) (Z : List (List A)) (b e : ℕ) :
    IsExtendablePreSeq p q Ω Z b e =
      (IsPreSeqAt p q Ω Z b e ∧ ∃ w b', IsSliceAt Ω w b' b ∧ IsPreSeq p q (w :: Z)) := rfl

lemma IsExtendableSufSeq.symm {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (h : IsExtendableSufSeq p q Ω Y b e) : IsExtendableSufSeq q p Ω Y b e :=
  ⟨⟨h.1.1.symm, h.1.2⟩,
    let ⟨w, e', hs, hYw⟩ := h.2; ⟨w, e', hs, hYw.symm⟩⟩

lemma IsExtendablePreSeq.symm {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (h : IsExtendablePreSeq p q Ω Z b e) : IsExtendablePreSeq q p Ω Z b e :=
  ⟨⟨h.1.1.symm, h.1.2⟩,
    let ⟨w, b', hs, hwZ⟩ := h.2; ⟨w, b', hs, hwZ.symm⟩⟩

lemma isExtendablePreSeq_reverse_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsExtendableSufSeq p.reverse q.reverse Ω.reverse (revWordSeq Z)
        (Ω.length - e) (Ω.length - b) ↔
      IsExtendablePreSeq p q Ω Z b e := by
  rw [isExtendableSufSeq_def, isExtendablePreSeq_def, isPreSeqAt_reverse_iff hbe he]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨wr, e', hwr, hseq⟩
    have hbR : Ω.length - b ≤ e' := hwr.1
    have heR : e' ≤ Ω.length := by simpa using hwr.2.1
    refine ⟨wr.reverse, Ω.length - e', ?_, ?_⟩
    · have hr := hwr.reverse
      rw [List.length_reverse, show Ω.length - (Ω.length - b) = b by omega] at hr
      simpa using hr
    · rw [isPreSeq_iff_isSufSeq_reverse, revWordSeq_cons, List.reverse_reverse]
      exact hseq
  · rintro ⟨w, b', hw, hseq⟩
    have hb' : b' ≤ b := hw.1
    have hb : b ≤ Ω.length := hw.2.1
    refine ⟨w.reverse, Ω.length - b', ?_, ?_⟩
    · exact hw.reverse
    · rw [← revWordSeq_cons]
      exact isPreSeq_iff_isSufSeq_reverse.mp hseq

lemma isExtendableSufSeq_reverse_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsExtendablePreSeq p.reverse q.reverse Ω.reverse (revWordSeq Y)
        (Ω.length - e) (Ω.length - b) ↔
      IsExtendableSufSeq p q Ω Y b e :=
  rev_dual_of_pre_iff IsExtendableSufSeq IsExtendablePreSeq
    (fun p' q' Ω' Z' b' e' ↦ isExtendablePreSeq_reverse_iff (p := p') (q := q') (Ω := Ω') (Z := Z')
      (b := b') (e := e')) hbe he

/-- A tight capped `{p, q}`-suffix sequence is not extendable. -/
lemma IsCappedSufSeq.not_extendable {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (ht : IsTightSufSeq p q Y) (hc : IsCappedSufSeq p q Ω Y b e) :
    ¬ IsExtendableSufSeq p q Ω Y b e := by
  rintro ⟨_, w, e', hw, hYw⟩
  obtain ⟨w₀, hw₀_ne, hw₀_pre, htight₀⟩ := ht.exists_tight_snoc_of_isSufSeq_snoc hYw
  have hY_ne : Y.flatten ≠ [] :=
    (show IsAffixSeq p q false Y by simp [hc.1.1]).flatten_ne_nil
  have hbe_lt : b < e := by
    have hlen := hc.1.2.length_eq
    have hpos := List.length_pos_of_ne_nil hY_ne
    omega
  have hw₀_len_le : w₀.length ≤ w.length := hw₀_pre.length_le
  have hw_len : w.length = e' - e := hw.length_eq
  have he' : e' ≤ Ω.length := hw.2.1
  have he_e' : e ≤ e' := hw.1
  have hew_le : e + w₀.length ≤ Ω.length := by omega
  have hslice₀ : IsSliceAt Ω (Y ++ [w₀]).flatten b (e + w₀.length) := by
    refine ⟨by omega, hew_le, ?_⟩
    have hsplit := wordSlice_append_split Ω (i := b) (k := e) (j := e + w₀.length)
      hc.1.2.1 (Nat.le_add_right _ _)
    rw [← hsplit, hc.1.2.2.2, List.flatten_append, List.flatten_singleton]
    congr 1
    have hww : wordSlice Ω e (e + w₀.length) = wordSlice w 0 w₀.length := by
      rw [← hw.2.2, wordSlice_wordSlice (by omega)]
      simp
    rw [hww, wordSlice_zero_left, ← List.prefix_iff_eq_take.mp hw₀_pre]
  have htight_at : IsTightAffixSeqAt p q Ω false (Y ++ [w₀]) b (e + w₀.length) :=
    ⟨(isTightAffixSeq_false _ _ _).mpr htight₀, hslice₀⟩
  have hinter : SliceIntersect b e b (e + w₀.length) := by
    rw [sliceIntersect_iff]; omega
  have hle := hc.2 false (Y ++ [w₀]) b (e + w₀.length) htight_at hinter
  have hw₀_pos := List.length_pos_of_ne_nil hw₀_ne
  omega

/-- Dual: a tight capped `{p, q}`-prefix sequence is not extendable. -/
lemma IsCappedPreSeq.not_extendable {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (ht : IsTightPreSeq p q Z) (hc : IsCappedPreSeq p q Ω Z b e) :
    ¬ IsExtendablePreSeq p q Ω Z b e := by
  have hb := hc.1.2.1
  have he := hc.1.2.2.1
  have htr : IsTightSufSeq p.reverse q.reverse (revWordSeq Z) :=
    isTightPreSeq_iff_isTightSufSeq_reverse.mp ht
  have hcr : IsCappedSufSeq p.reverse q.reverse Ω.reverse (revWordSeq Z)
      (Ω.length - e) (Ω.length - b) :=
    (isCappedPreSeq_reverse_iff hb he).mpr hc
  intro hext
  exact hcr.not_extendable htr ((isExtendablePreSeq_reverse_iff hb he).mpr hext)

/-- Witnessed capped-bridged relation (`L1213`) for `(Y, Z)` inside `Ω` at `[b₁, e₁)` and
`[b₂, e₂)` via bridge `(α, β, γ)`. -/
def IsCappedBridgedWith (p q Ω : List A) (Y Z : List (List A))
    (b₁ e₁ b₂ e₂ : ℕ) (α β γ : List A) : Prop :=
  IsCappedSufSeq p q Ω Y b₁ e₁ ∧
  IsCappedPreSeq p q Ω Z b₂ e₂ ∧
  e₁ ≤ b₂ ∧
  IsSliceAt Ω β e₁ b₂ ∧
  IsBridge p q Y Z α β γ

/-- `(Y, Z)` is capped-bridged inside `Ω`. -/
def IsCappedBridged (p q Ω : List A) (Y Z : List (List A)) (b₁ e₁ b₂ e₂ : ℕ) : Prop :=
  ∃ α β γ : List A, IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ

lemma isCappedBridgedWith_def (p q Ω : List A) (Y Z : List (List A))
    (b₁ e₁ b₂ e₂ : ℕ) (α β γ : List A) :
    IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ =
      (IsCappedSufSeq p q Ω Y b₁ e₁ ∧ IsCappedPreSeq p q Ω Z b₂ e₂ ∧
        e₁ ≤ b₂ ∧ IsSliceAt Ω β e₁ b₂ ∧ IsBridge p q Y Z α β γ) := rfl

lemma isCappedBridged_def (p q Ω : List A) (Y Z : List (List A)) (b₁ e₁ b₂ e₂ : ℕ) :
    IsCappedBridged p q Ω Y Z b₁ e₁ b₂ e₂ =
      ∃ α β γ : List A, IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ := rfl

lemma IsCappedBridgedWith.symm {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A}
    (h : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ) :
    IsCappedBridgedWith q p Ω Y Z b₁ e₁ b₂ e₂ α β γ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2.symm⟩

lemma IsCappedBridgedWith.reverse {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A}
    (h : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ) :
    IsCappedBridgedWith p.reverse q.reverse Ω.reverse (revWordSeq Z) (revWordSeq Y)
      (Ω.length - e₂) (Ω.length - b₂) (Ω.length - e₁) (Ω.length - b₁)
      γ.reverse β.reverse α.reverse := by
  have hb₁ : b₁ ≤ e₁ := h.1.1.2.1; have he₁ : e₁ ≤ b₂ := h.2.2.1
  have hb₂ : b₂ ≤ e₂ := h.2.1.1.2.1; have he₂ : e₂ ≤ Ω.length := h.2.1.1.2.2.1
  exact ⟨(isCappedPreSeq_reverse_iff hb₂ he₂).mpr h.2.1,
    (isCappedSufSeq_reverse_iff hb₁ (by omega)).mpr h.1, by omega,
    h.2.2.2.1.reverse, h.2.2.2.2.reverse⟩

lemma isCappedBridgedWith_reverse_iff {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A}
    (hb₁ : b₁ ≤ e₁) (he₂ : e₂ ≤ Ω.length) (heb : e₁ ≤ b₂) (hb₂ : b₂ ≤ e₂) :
    IsCappedBridgedWith p.reverse q.reverse Ω.reverse (revWordSeq Z) (revWordSeq Y)
        (Ω.length - e₂) (Ω.length - b₂) (Ω.length - e₁) (Ω.length - b₁)
        γ.reverse β.reverse α.reverse ↔
      IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ := by
  constructor
  · intro hr
    have h' := hr.reverse
    simp only [List.reverse_reverse, revWordSeq_revWordSeq, List.length_reverse,
      show Ω.length - (Ω.length - b₁) = b₁ by omega,
      show Ω.length - (Ω.length - e₁) = e₁ by omega,
      show Ω.length - (Ω.length - b₂) = b₂ by omega,
      show Ω.length - (Ω.length - e₂) = e₂ by omega] at h'
    exact h'
  · exact IsCappedBridgedWith.reverse

lemma isCappedBridged_reverse_iff {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} (hb₁ : b₁ ≤ e₁) (he₂ : e₂ ≤ Ω.length) (heb : e₁ ≤ b₂) (hb₂ : b₂ ≤ e₂) :
    IsCappedBridged p.reverse q.reverse Ω.reverse (revWordSeq Z) (revWordSeq Y)
        (Ω.length - e₂) (Ω.length - b₂) (Ω.length - e₁) (Ω.length - b₁) ↔
      IsCappedBridged p q Ω Y Z b₁ e₁ b₂ e₂ := by
  constructor
  · rintro ⟨gr, br, ar, hr⟩
    have hr' : IsCappedBridgedWith p.reverse q.reverse Ω.reverse (revWordSeq Z) (revWordSeq Y)
        (Ω.length - e₂) (Ω.length - b₂) (Ω.length - e₁) (Ω.length - b₁)
        gr.reverse.reverse br.reverse.reverse ar.reverse.reverse := by simpa using hr
    exact ⟨ar.reverse, br.reverse, gr.reverse,
      (isCappedBridgedWith_reverse_iff hb₁ he₂ heb hb₂).mp hr'⟩
  · rintro ⟨α, β, γ, h⟩
    exact ⟨γ.reverse, β.reverse, α.reverse, h.reverse⟩

/-- Crucial nonemptiness of `β` in a capped-bridged pair (`Erratum #4`): if `(Y, Z)` is
capped-bridged inside `Ω` with bridge `(α, β, γ)`, then `β ≠ []`. -/
theorem IsCappedBridgedWith.beta_ne_nil {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A}
    (h : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ) : β ≠ [] := by
  intro hbn
  subst hbn
  have hpq : p.length = q.length := h.2.2.2.2.1.1
  have hb₁ : b₁ ≤ e₁ := h.1.1.2.1
  have he₁_len : e₁ ≤ Ω.length := h.1.1.2.2.1
  have hb₂ : b₂ ≤ e₂ := h.2.1.1.2.1
  have he₂_len : e₂ ≤ Ω.length := h.2.1.1.2.2.1
  have hb_eq : e₁ = b₂ := by
    have hlen := h.2.2.2.1.length_eq
    have h1 := h.2.2.1
    simp only [List.length_nil] at hlen
    omega
  subst hb_eq
  let t := flp p q α ++ flp p q γ
  have ht_in : InPair p q t := by
    obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp h.2.2.2.2.2.2.1.1
    have hfl := pickPair_eq_pflp_mflp_sflp hpq hbt
    rw [← flp_def, ← h.2.2.2.2.2.2.1.2.2.1.flp_eq_sflp, mflp_nil_mid, List.append_nil] at hfl
    exact inPair_iff_exists_pickPair.mpr ⟨!bt, hfl.symm⟩
  have ha_len : (flp p q α).length = α.length := length_flp hpq
  have hg_len : (flp p q γ).length = γ.length := length_flp hpq
  have ha_pos : 0 < α.length := List.length_pos_of_ne_nil h.2.2.2.2.2.2.1.alpha_ne_nil
  have hg_pos : 0 < γ.length := List.length_pos_of_ne_nil h.2.2.2.2.2.2.1.gamma_ne_nil
  have ha_le_Y : α.length ≤ e₁ - b₁ := by
    have := h.2.2.2.2.2.2.2.1.length_le
    rw [h.1.1.2.length_eq] at this
    omega
  have hg_le_Z : γ.length ≤ e₂ - e₁ := by
    have := h.2.2.2.2.2.2.2.2.length_le
    rw [h.2.1.1.2.length_eq] at this
    omega
  have hY_slice : wordSlice Ω (e₁ - α.length) e₁ = flp p q α := by
    have hs := h.2.2.2.2.2.2.2.1
    rw [List.suffix_iff_eq_drop, ← h.1.1.2.2.2] at hs
    have hlen_w : (wordSlice Ω b₁ e₁).length = e₁ - b₁ := length_wordSlice_of_le Ω he₁_len
    rw [← wordSlice_length_right (wordSlice Ω b₁ e₁)
        ((wordSlice Ω b₁ e₁).length - (flp p q α).length),
      hlen_w, ha_len, wordSlice_wordSlice (by omega)] at hs
    simpa [show b₁ + (e₁ - b₁ - α.length) = e₁ - α.length by omega,
      show b₁ + (e₁ - b₁) = e₁ by omega] using hs.symm
  have hZ_slice : wordSlice Ω e₁ (e₁ + γ.length) = flp p q γ := by
    have hp := h.2.2.2.2.2.2.2.2
    rw [List.prefix_iff_eq_take, ← h.2.1.1.2.2.2] at hp
    rw [← wordSlice_zero_left (wordSlice Ω e₁ e₂) (flp p q γ).length,
      hg_len, wordSlice_wordSlice (by omega)] at hp
    simpa [Nat.add_zero] using hp.symm
  have hslice_t : IsSliceAt Ω [t].flatten (e₁ - α.length) (e₁ + γ.length) := by
    refine ⟨by omega, by omega, ?_⟩
    rw [List.flatten_singleton]
    dsimp only [t]
    rw [← hY_slice, ← hZ_slice]
    exact (wordSlice_append_split Ω (i := e₁ - α.length) (k := e₁) (j := e₁ + γ.length)
      (by omega) (Nat.le_add_right _ _)).symm
  have ht_tight : IsTightAffixSeqAt p q Ω false [t] (e₁ - α.length) (e₁ + γ.length) := by
    refine ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in ?_), hslice_t⟩
    intro htn
    have := congrArg List.length htn
    simp only [t, List.length_append, ha_len, hg_len, List.length_nil] at this
    omega
  have hinter : SliceIntersect b₁ e₁ (e₁ - α.length) (e₁ + γ.length) := by
    rw [sliceIntersect_iff]; omega
  have hle := h.1.2 false [t] (e₁ - α.length) (e₁ + γ.length) ht_tight hinter
  omega

/-- Suffix sequence `Y` at `[b, e)` inside `Ω` is blocked (`L5587`): it is capped and no
tight `{p, q}`-prefix sequence `Z` makes `(Y, Z)` capped-bridged inside `Ω`. -/
def IsBlockedSufSeq (p q Ω : List A) (Y : List (List A)) (b e : ℕ) : Prop :=
  IsCappedSufSeq p q Ω Y b e ∧
  ¬ ∃ Z bZ eZ α β γ, IsTightPreSeq p q Z ∧ IsCappedBridgedWith p q Ω Y Z b e bZ eZ α β γ

/-- Prefix sequence `Z` at `[b, e)` inside `Ω` is blocked: it is capped and no tight
`{p, q}`-suffix sequence `Y` makes `(Y, Z)` capped-bridged inside `Ω`. -/
def IsBlockedPreSeq (p q Ω : List A) (Z : List (List A)) (b e : ℕ) : Prop :=
  IsCappedPreSeq p q Ω Z b e ∧
  ¬ ∃ Y bY eY α β γ, IsTightSufSeq p q Y ∧ IsCappedBridgedWith p q Ω Y Z bY eY b e α β γ

lemma isBlockedSufSeq_def (p q Ω : List A) (Y : List (List A)) (b e : ℕ) :
    IsBlockedSufSeq p q Ω Y b e =
      (IsCappedSufSeq p q Ω Y b e ∧
        ¬ ∃ Z bZ eZ α β γ, IsTightPreSeq p q Z ∧
          IsCappedBridgedWith p q Ω Y Z b e bZ eZ α β γ) := rfl

lemma isBlockedPreSeq_def (p q Ω : List A) (Z : List (List A)) (b e : ℕ) :
    IsBlockedPreSeq p q Ω Z b e =
      (IsCappedPreSeq p q Ω Z b e ∧
        ¬ ∃ Y bY eY α β γ, IsTightSufSeq p q Y ∧
          IsCappedBridgedWith p q Ω Y Z bY eY b e α β γ) := rfl

lemma IsBlockedSufSeq.symm {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (h : IsBlockedSufSeq p q Ω Y b e) : IsBlockedSufSeq q p Ω Y b e := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨Z, bZ, eZ, α, β, γ, hZt, hcb⟩
  exact h.2 ⟨Z, bZ, eZ, α, β, γ, hZt.symm, hcb.symm⟩

lemma IsBlockedPreSeq.symm {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (h : IsBlockedPreSeq p q Ω Z b e) : IsBlockedPreSeq q p Ω Z b e := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨Y, bY, eY, α, β, γ, hYt, hcb⟩
  exact h.2 ⟨Y, bY, eY, α, β, γ, hYt.symm, hcb.symm⟩

lemma isBlockedPreSeq_reverse_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsBlockedSufSeq p.reverse q.reverse Ω.reverse (revWordSeq Z)
        (Ω.length - e) (Ω.length - b) ↔
      IsBlockedPreSeq p q Ω Z b e := by
  rw [isBlockedSufSeq_def, isBlockedPreSeq_def, isCappedPreSeq_reverse_iff hbe he]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨Yr, bYr, eYr, gr, br, ar, hYr_t, hcb⟩
    have hcb' : IsCappedBridgedWith p.reverse q.reverse Ω.reverse (revWordSeq Z)
        (revWordSeq (revWordSeq Yr)) (Ω.length - e) (Ω.length - b) bYr eYr
        gr.reverse.reverse br.reverse.reverse ar.reverse.reverse := by simpa using hcb
    have hcb_rev := hcb'.reverse
    simp only [List.reverse_reverse, revWordSeq_revWordSeq, List.length_reverse,
      show Ω.length - (Ω.length - b) = b by omega,
      show Ω.length - (Ω.length - e) = e by omega] at hcb_rev
    exact ⟨revWordSeq Yr, Ω.length - eYr, Ω.length - bYr, ar.reverse, br.reverse, gr.reverse,
      by simpa using isTightPreSeq_iff_isTightSufSeq_reverse.mp hYr_t, hcb_rev⟩
  · rintro ⟨Y, bY, eY, α, β, γ, hYt, hcb⟩
    exact ⟨revWordSeq Y, Ω.length - eY, Ω.length - bY, γ.reverse, β.reverse, α.reverse,
      isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt), hcb.reverse⟩

lemma isBlockedSufSeq_reverse_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsBlockedPreSeq p.reverse q.reverse Ω.reverse (revWordSeq Y)
        (Ω.length - e) (Ω.length - b) ↔
      IsBlockedSufSeq p q Ω Y b e :=
  rev_dual_of_pre_iff IsBlockedSufSeq IsBlockedPreSeq
    (fun p' q' Ω' Z' b' e' ↦ isBlockedPreSeq_reverse_iff (p := p') (q := q') (Ω := Ω') (Z := Z')
      (b := b') (e := e')) hbe he

end CappedAndBlocked

end Papers.arxiv_2610_31967
