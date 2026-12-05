module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import Papers.arxiv_2610_00775.Basic

/-!
# Permutations Avoiding `1-23-4` and `1-3-2`

Permutations on `Fin n` avoiding both the vincular pattern `1-23-4` and the classical pattern
`1-3-2` enumerated by $a_n$ (OEIS A005773) in Section 3 of Yaqubi and Mirzavaziri
(`arXiv:2610.00775v1`).

## Main definitions

- `perm1234`: the length-`4` increasing pattern `1234`, used with `Equiv.Perm.AvoidsVincularMid`
  for the vincular pattern `1-23-4`.

## Main results

- `containsVincularMid_perm1234_iff`, `avoidsVincularMid_perm1234_iff`: explicit index
  characterizations of containing/avoiding `1-23-4`.
- `card_perm_avoidsVincularMid_perm1234_and_perm132`: permutations of `Fin n` avoiding both
  `1-23-4` and `1-3-2` are enumerated by `perfectLatticeCount n`.

## Source correspondence

- `Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
  (`arXiv:2610.00775v1`, Section 3, lines 943–945):
  - `\label{prop:avoiding-permutations}`: `card_perm_avoidsVincularMid_perm1234_and_perm132`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_00775

/-! ### 4. Permutations Avoiding Vincular `1-23-4` and Classical `1-3-2` -/

section AvoidingPermutations

/-- The increasing pattern `1234` of size `4`, used with `Equiv.Perm.AvoidsVincularMid` to
represent the middle-adjacent vincular pattern `1-23-4`. -/
def perm1234 : PatternPerm :=
  PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide)

/-- Definitional unfolding of `perm1234`. -/
theorem perm1234_def :
    perm1234 = PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide) := by rfl

/-- Size of `perm1234` is `4`. -/
@[simp, grind =]
theorem size_perm1234 : perm1234.size = 4 := by rw [perm1234_def, PatternPerm.size_ofList]; rfl

/-- Values of `perm1234.perm` are the identity `i ↦ i`. -/
@[simp, grind =]
theorem val_perm_perm1234 (i : Fin perm1234.size) : (perm1234.perm i).val = i.val := by
  revert i; decide

/-- Explicit index characterization of `Equiv.Perm.ContainsVincularMid perm1234` (`1-23-4`). -/
theorem containsVincularMid_perm1234_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsVincularMid perm1234 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₃.val = i₂.val + 1 ∧ i₃ < i₄ ∧
        σ i₁ < σ i₂ ∧ σ i₂ < σ i₃ ∧ σ i₃ < σ i₄ := by
  rw [Equiv.Perm.containsVincularMid_def]
  have hp : ∀ k : Fin 4, (perm1234.perm (k.cast size_perm1234.symm)).val = k.val := fun k ↦ by
    rw [val_perm_perm1234]; rfl
  constructor
  · rintro ⟨_, i₁, i₂, i₃, i₄, h12, h23, h34, hiso⟩; rw [isOrderIsomorphic_def] at hiso
    exact ⟨i₁, i₂, i₃, i₄, h12, h23, h34, (hiso 0 1).mpr (by rw [Fin.lt_def, hp, hp]; decide),
      (hiso 1 2).mpr (by rw [Fin.lt_def, hp, hp]; decide),
      (hiso 2 3).mpr (by rw [Fin.lt_def, hp, hp]; decide)⟩
  · rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h1, h2, h3⟩
    refine ⟨size_perm1234, i₁, i₂, i₃, i₄, h12, h23, h34,
      (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩
    rw [Fin.lt_def] at h1 h2 h3 ⊢; rw [Fin.lt_def, hp, hp]
    fin_cases u <;> fin_cases v <;> dsimp at * <;> omega

/-- Explicit index characterization of `Equiv.Perm.AvoidsVincularMid perm1234` (`1-23-4`). -/
theorem avoidsVincularMid_perm1234_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsVincularMid perm1234 ↔
      ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → i₃ < i₄ →
        ¬ (σ i₁ < σ i₂ ∧ σ i₂ < σ i₃ ∧ σ i₃ < σ i₄) := by
  rw [Equiv.Perm.avoidsVincularMid_iff, containsVincularMid_perm1234_iff]
  exact ⟨fun h i₁ i₂ i₃ i₄ a b c ⟨d, e, f⟩ ↦ h ⟨i₁, i₂, i₃, i₄, a, b, c, d, e, f⟩,
    fun h ⟨i₁, i₂, i₃, i₄, a, b, c, d, e, f⟩ ↦ h i₁ i₂ i₃ i₄ a b c ⟨d, e, f⟩⟩

private def AvoidsVincular123 {n : ℕ} (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i₁ i₂ i₃ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → ¬ (τ i₁ < τ i₂ ∧ τ i₂ < τ i₃)
private instance instDecidablePredAvoidsVincular123 {n : ℕ} :
    DecidablePred (@AvoidsVincular123 n) := fun τ ↦ inferInstanceAs (Decidable
  (∀ i₁ i₂ i₃ : Fin n, i₁ < i₂ → i₃.val = i₂.val + 1 → ¬ (τ i₁ < τ i₂ ∧ τ i₂ < τ i₃)))
private def embedL {m : ℕ} (k : Fin (m + 1)) (x : Fin k.val) : Fin (m + 1) :=
  ⟨x.val, by have := k.isLt; have := x.isLt; omega⟩
private def embedR {m : ℕ} (k : Fin (m + 1)) (y : Fin (m - k.val)) : Fin (m + 1) :=
  ⟨k.val + 1 + y.val, by have := k.isLt; have := y.isLt; omega⟩
private def unembedR {m : ℕ} (k : Fin (m + 1)) {i : Fin (m + 1)} (hi : k.val < i.val) :
    Fin (m - k.val) := ⟨i.val - (k.val + 1), by have := i.isLt; have := k.isLt; omega⟩
@[simp] private theorem val_embedL {m : ℕ} (k : Fin (m + 1)) (x : Fin k.val) :
    (embedL k x).val = x.val := rfl
@[simp] private theorem val_embedR {m : ℕ} (k : Fin (m + 1)) (y : Fin (m - k.val)) :
    (embedR k y).val = k.val + 1 + y.val := rfl
@[simp] private theorem embedR_unembedR {m : ℕ} (k : Fin (m + 1)) {i : Fin (m + 1)}
    (hi : k.val < i.val) : embedR k (unembedR k hi) = i := Fin.ext (by simp [unembedR]; omega)
@[simp] private theorem embedL_lt_iff {m : ℕ} (k : Fin (m + 1)) (x₁ x₂ : Fin k.val) :
    embedL k x₁ < embedL k x₂ ↔ x₁ < x₂ := Iff.rfl
@[simp] private theorem embedR_lt_iff {m : ℕ} (k : Fin (m + 1)) (y₁ y₂ : Fin (m - k.val)) :
    embedR k y₁ < embedR k y₂ ↔ y₁ < y₂ := by rw [Fin.lt_def, Fin.lt_def]; simp
private def skewMaxFun {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) (i : Fin (m + 1)) : Fin (m + 1) :=
  if hi : i.val < k.val then
    ⟨(m - k.val) + (σL ⟨i.val, hi⟩).val, by have := k.isLt; have := (σL ⟨i.val, hi⟩).isLt; omega⟩
  else if heq : i.val = k.val then ⟨m, Nat.lt_succ_self m⟩
  else ⟨(σR ⟨i.val - (k.val + 1), by have := i.isLt; have := k.isLt; omega⟩).val,
    by have := k.isLt
       have := (σR ⟨i.val - (k.val + 1), by have := i.isLt; have := k.isLt; omega⟩).isLt; omega⟩
private theorem val_skewMaxFun_lt {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) {i : Fin (m + 1)} (hi : i.val < k.val) :
    (skewMaxFun k σL σR i).val = (m - k.val) + (σL ⟨i.val, hi⟩).val := by
  simp [skewMaxFun, hi]
private theorem val_skewMaxFun_eq {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) : (skewMaxFun k σL σR k).val = m := by
  simp [skewMaxFun]
private theorem val_skewMaxFun_gt {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) {i : Fin (m + 1)} (hi : k.val < i.val) :
    (skewMaxFun k σL σR i).val = (σR (unembedR k hi)).val := by
  have h1 : ¬ i.val < k.val := by omega
  have h2 : i.val ≠ k.val := by omega
  simp [skewMaxFun, h1, h2, unembedR]
private theorem skewMaxFun_injective {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) :
    Function.Injective (skewMaxFun k σL σR) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; have hk := k.isLt
  rcases lt_trichotomy i₁.val k.val with h1 | h1 | h1 <;>
    rcases lt_trichotomy i₂.val k.val with h2 | h2 | h2
  · rw [val_skewMaxFun_lt k σL σR h1, val_skewMaxFun_lt k σL σR h2] at hv
    have hL := congrArg Fin.val (σL.injective (Fin.ext (show (σL ⟨i₁.val, h1⟩).val =
      (σL ⟨i₂.val, h2⟩).val by omega)))
    exact Fin.ext hL
  · rw [val_skewMaxFun_lt k σL σR h1, show i₂ = k from Fin.ext h2, val_skewMaxFun_eq] at hv
    have := (σL ⟨i₁.val, h1⟩).isLt; omega
  · rw [val_skewMaxFun_lt k σL σR h1, val_skewMaxFun_gt k σL σR h2] at hv
    have := (σR (unembedR k h2)).isLt; omega
  · rw [show i₁ = k from Fin.ext h1, val_skewMaxFun_eq, val_skewMaxFun_lt k σL σR h2] at hv
    have := (σL ⟨i₂.val, h2⟩).isLt; omega
  · exact Fin.ext (h1.trans h2.symm)
  · rw [show i₁ = k from Fin.ext h1, val_skewMaxFun_eq, val_skewMaxFun_gt k σL σR h2] at hv
    have := (σR (unembedR k h2)).isLt; omega
  · rw [val_skewMaxFun_gt k σL σR h1, val_skewMaxFun_lt k σL σR h2] at hv
    have := (σR (unembedR k h1)).isLt; omega
  · rw [val_skewMaxFun_gt k σL σR h1, show i₂ = k from Fin.ext h2, val_skewMaxFun_eq] at hv
    have := (σR (unembedR k h1)).isLt; omega
  · rw [val_skewMaxFun_gt k σL σR h1, val_skewMaxFun_gt k σL σR h2] at hv
    have hR := congrArg (embedR k) (σR.injective (Fin.ext hv)); simpa using hR
private noncomputable def skewMaxGlue {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (skewMaxFun k σL σR)
    (Finite.injective_iff_bijective.mp (skewMaxFun_injective k σL σR))
@[simp] private theorem val_skewMaxGlue_embedL {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) (x : Fin k.val) :
    (skewMaxGlue k σL σR (embedL k x)).val = (m - k.val) + (σL x).val :=
  val_skewMaxFun_lt k σL σR x.isLt
@[simp] private theorem val_skewMaxGlue_eq {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) : (skewMaxGlue k σL σR k).val = m :=
  val_skewMaxFun_eq k σL σR
@[simp] private theorem val_skewMaxGlue_embedR {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) (y : Fin (m - k.val)) :
    (skewMaxGlue k σL σR (embedR k y)).val = (σR y).val := by
  change (skewMaxFun k σL σR (embedR k y)).val = _
  rw [val_skewMaxFun_gt k σL σR (by simp; omega)]; congr 2; ext; simp [unembedR]
@[simp] private theorem lt_skewMaxGlue_embedL_iff {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) (x₁ x₂ : Fin k.val) :
    skewMaxGlue k σL σR (embedL k x₁) < skewMaxGlue k σL σR (embedL k x₂) ↔ σL x₁ < σL x₂ := by
  rw [Fin.lt_def, Fin.lt_def]; simp
@[simp] private theorem lt_skewMaxGlue_embedR_iff {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val)))
    (y₁ y₂ : Fin (m - k.val)) :
    skewMaxGlue k σL σR (embedR k y₁) < skewMaxGlue k σL σR (embedR k y₂) ↔ σR y₁ < σR y₂ := by
  rw [Fin.lt_def, Fin.lt_def]; simp
private theorem symm_top_skewMaxGlue {m : ℕ} (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val))
    (σR : Equiv.Perm (Fin (m - k.val))) :
    (skewMaxGlue k σL σR).symm ⟨m, Nat.lt_succ_self m⟩ = k :=
  (Equiv.symm_apply_eq _).mpr (Fin.ext (val_skewMaxGlue_eq k σL σR).symm)
private theorem skewMaxGlue_injective {m : ℕ} (k : Fin (m + 1)) :
    Function.Injective (fun p : Equiv.Perm (Fin k.val) × Equiv.Perm (Fin (m - k.val)) ↦
      skewMaxGlue k p.1 p.2) := by
  rintro ⟨σL₁, σR₁⟩ ⟨σL₂, σR₂⟩ h
  refine Prod.ext (Equiv.ext fun x ↦ Fin.ext ?_) (Equiv.ext fun y ↦ Fin.ext ?_)
  · have hx := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ (σ (embedL k x)).val) h
    change (skewMaxGlue k σL₁ σR₁ (embedL k x)).val =
        (skewMaxGlue k σL₂ σR₂ (embedL k x)).val at hx
    rw [val_skewMaxGlue_embedL, val_skewMaxGlue_embedL] at hx
    exact Nat.add_left_cancel hx
  · have hy := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ (σ (embedR k y)).val) h
    change (skewMaxGlue k σL₁ σR₁ (embedR k y)).val =
        (skewMaxGlue k σL₂ σR₂ (embedR k y)).val at hy
    rwa [val_skewMaxGlue_embedR, val_skewMaxGlue_embedR] at hy
private theorem bounds_skewMaxGlue {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) (i : Fin (m + 1)) :
    (i.val ≤ k.val → m - k.val ≤ (skewMaxGlue k σL σR i).val) ∧
    (k.val < i.val → (skewMaxGlue k σL σR i).val < m - k.val) := by
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · rcases lt_or_eq_of_le hle with hlt | heq
    · change _ ≤ (skewMaxFun k σL σR i).val; rw [val_skewMaxFun_lt k σL σR hlt]; omega
    · rw [show i = k from Fin.ext heq, val_skewMaxGlue_eq]; omega
  · rw [← embedR_unembedR k hgt, val_skewMaxGlue_embedR]; exact (σR _).isLt
private theorem exists_skewMaxGlue_of_avoids132 {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (h132 : σ.AvoidsPattern PatternPerm.perm132) :
    ∃ (k : Fin (m + 1)) (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))),
      σ = skewMaxGlue k σL σR := by
  let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩; let k : Fin (m + 1) := σ.symm top
  have hk := k.isLt; have hσk : σ k = top := σ.apply_symm_apply top
  have hne_lt : ∀ i : Fin (m + 1), i ≠ k → (σ i).val < m := fun i hi ↦ by
    have hne : σ i ≠ top := fun h ↦ hi (σ.injective (h.trans hσk.symm))
    have := (σ i).isLt; have : (σ i).val ≠ m := fun hv ↦ hne (Fin.ext hv); omega
  have hcross : ∀ i j : Fin (m + 1), i < k → k < j → σ j < σ i := fun i j hik hkj ↦ by
    have hij : σ i ≠ σ j := σ.injective.ne (hik.trans hkj).ne
    rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm hij
    · exfalso; refine (Equiv.Perm.avoidsPattern_perm132_iff σ).mp h132 i k j hik hkj ⟨hgt, ?_⟩
      rw [Fin.lt_def, hσk]; exact hne_lt j hkj.ne'
  have hleft : ∀ i : Fin (m + 1), i.val < k.val → m - k.val ≤ (σ i).val := fun i hik ↦ by
    let f : Fin (m - k.val) → Fin (σ i).val := fun y ↦ ⟨(σ (embedR k y)).val,
      Fin.lt_def.mp (hcross i (embedR k y) (Fin.lt_def.mpr hik) (by rw [Fin.lt_def]; simp; omega))⟩
    have hf : Function.Injective f := fun y₁ y₂ h ↦ by
      have hfv : (f y₁).val = (f y₂).val := congrArg Fin.val h
      have heq : σ (embedR k y₁) = σ (embedR k y₂) := Fin.ext hfv
      have hσ := congrArg Fin.val (σ.injective heq); rw [val_embedR, val_embedR] at hσ
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective f hf
  have hright : ∀ j : Fin (m + 1), k.val < j.val → (σ j).val < m - k.val := fun j hkj ↦ by
    have hjm : (σ j).val < m := hne_lt j (by intro he; have := congrArg Fin.val he; omega)
    let ix : Fin (k.val + 1) → Fin (m + 1) := fun x ↦ ⟨x.val, by have := x.isLt; omega⟩
    have hgt : ∀ x : Fin (k.val + 1), (σ j).val < (σ (ix x)).val := fun x ↦ by
      by_cases hx : x.val < k.val
      · exact Fin.lt_def.mp (hcross (ix x) j (Fin.lt_def.mpr hx) (Fin.lt_def.mpr hkj))
      · rw [show ix x = k from Fin.ext (by have := x.isLt; dsimp [ix]; omega), hσk]; exact hjm
    let g : Fin (k.val + 1) → Fin (m - (σ j).val) := fun x ↦
      ⟨(σ (ix x)).val - ((σ j).val + 1), by have := hgt x; have := (σ (ix x)).isLt; omega⟩
    have hg : Function.Injective g := fun x₁ x₂ h ↦ by
      have hgv : (g x₁).val = (g x₂).val := congrArg Fin.val h; dsimp [g] at hgv
      have := hgt x₁; have := hgt x₂
      have heq : (σ (ix x₁)).val = (σ (ix x₂)).val := by omega
      have hσ := congrArg Fin.val (σ.injective (Fin.ext heq))
      dsimp [ix] at hσ; exact Fin.ext hσ
    have hle : k.val + 1 ≤ m - (σ j).val := by simpa using Fintype.card_le_of_injective g hg
    omega
  let fL : Fin k.val → Fin k.val := fun x ↦ ⟨(σ (embedL k x)).val - (m - k.val), by
    have := hleft (embedL k x) x.isLt
    have := hne_lt (embedL k x)
      (by intro he; have := congrArg Fin.val he; simp at this; have := x.isLt; omega)
    omega⟩
  have hfL : Function.Injective fL := fun x₁ x₂ h ↦ by
    have hfv : (fL x₁).val = (fL x₂).val := congrArg Fin.val h; dsimp [fL] at hfv
    have := hleft (embedL k x₁) x₁.isLt; have := hleft (embedL k x₂) x₂.isLt
    have heq : (σ (embedL k x₁)).val = (σ (embedL k x₂)).val := by omega
    have hσ := congrArg Fin.val (σ.injective (Fin.ext heq))
    rw [val_embedL, val_embedL] at hσ; exact Fin.ext hσ
  let fR : Fin (m - k.val) → Fin (m - k.val) := fun y ↦
    ⟨(σ (embedR k y)).val, hright (embedR k y) (by simp; omega)⟩
  have hfR : Function.Injective fR := fun y₁ y₂ h ↦ by
    have hfv : (fR y₁).val = (fR y₂).val := congrArg Fin.val h
    have heq : σ (embedR k y₁) = σ (embedR k y₂) := Fin.ext hfv
    have hσ := congrArg Fin.val (σ.injective heq); rw [val_embedR, val_embedR] at hσ
    exact Fin.ext (by omega)
  let σL := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL)
  let σR := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)
  refine ⟨k, σL, σR, Equiv.ext fun i ↦ Fin.ext ?_⟩
  rcases lt_trichotomy i.val k.val with hik | heq | hki
  · change (σ i).val = (skewMaxGlue k σL σR (embedL k ⟨i.val, hik⟩)).val
    rw [val_skewMaxGlue_embedL]; change (σ i).val = (m - k.val) + (fL ⟨i.val, hik⟩).val
    dsimp [fL]; have := hleft i hik; change (σ i).val = (m - k.val) + ((σ i).val - (m - k.val))
    omega
  · rw [show i = k from Fin.ext heq, val_skewMaxGlue_eq, hσk]
  · rw [← embedR_unembedR k hki, val_skewMaxGlue_embedR]; rfl
private theorem avoids132_skewMaxGlue_iff {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) :
    (skewMaxGlue k σL σR).AvoidsPattern PatternPerm.perm132 ↔
      σL.AvoidsPattern PatternPerm.perm132 ∧ σR.AvoidsPattern PatternPerm.perm132 := by
  have hk := k.isLt; simp only [Equiv.Perm.avoidsPattern_perm132_iff]; constructor
  · intro h; exact ⟨fun a b c hab hbc h12 ↦
        h (embedL k a) (embedL k b) (embedL k c) (by simpa) (by simpa) (by simpa),
      fun a b c hab hbc h12 ↦
        h (embedR k a) (embedR k b) (embedR k c) (by simpa) (by simpa) (by simpa)⟩
  · rintro ⟨hL, hR⟩ a b c hab hbc ⟨h1, h2⟩
    have := a.isLt; have := b.isLt; have := c.isLt; rw [Fin.lt_def] at hab hbc
    by_cases ha : k.val < a.val
    · have hb : k.val < b.val := by omega
      have hc : k.val < c.val := by omega
      have h1' : skewMaxGlue k σL σR (embedR k (unembedR k ha)) <
          skewMaxGlue k σL σR (embedR k (unembedR k hc)) := by simpa using h1
      have h2' : skewMaxGlue k σL σR (embedR k (unembedR k hc)) <
          skewMaxGlue k σL σR (embedR k (unembedR k hb)) := by simpa using h2
      rw [lt_skewMaxGlue_embedR_iff] at h1' h2'
      exact hR (unembedR k ha) (unembedR k hb) (unembedR k hc)
        (by rw [Fin.lt_def]; dsimp [unembedR]; omega)
        (by rw [Fin.lt_def]; dsimp [unembedR]; omega) ⟨h1', h2'⟩
    · have ha_ge := (bounds_skewMaxGlue k σL σR a).1 (by omega)
      have hc_le : c.val ≤ k.val := by
        by_contra hgt; have := (bounds_skewMaxGlue k σL σR c).2 (by omega)
        rw [Fin.lt_def] at h1; omega
      have hc_lt : c.val < k.val := by
        rcases lt_or_eq_of_le hc_le with hlt | heq
        · exact hlt
        · rw [show c = k from Fin.ext heq, Fin.lt_def, val_skewMaxGlue_eq] at h2
          have := (skewMaxGlue k σL σR b).isLt; omega
      have ha_lt : a.val < k.val := by omega
      have hb_lt : b.val < k.val := by omega
      have h1' : skewMaxGlue k σL σR (embedL k ⟨a.val, ha_lt⟩) <
          skewMaxGlue k σL σR (embedL k ⟨c.val, hc_lt⟩) := h1
      have h2' : skewMaxGlue k σL σR (embedL k ⟨c.val, hc_lt⟩) <
          skewMaxGlue k σL σR (embedL k ⟨b.val, hb_lt⟩) := h2
      rw [lt_skewMaxGlue_embedL_iff] at h1' h2'
      exact hL ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩ ⟨c.val, hc_lt⟩ hab hbc ⟨h1', h2'⟩
private theorem avoidsVincular1234_skewMaxGlue_iff {m : ℕ} (k : Fin (m + 1))
    (σL : Equiv.Perm (Fin k.val)) (σR : Equiv.Perm (Fin (m - k.val))) :
    (skewMaxGlue k σL σR).AvoidsVincularMid perm1234 ↔
      AvoidsVincular123 σL ∧ σR.AvoidsVincularMid perm1234 := by
  have hk := k.isLt; rw [avoidsVincularMid_perm1234_iff, avoidsVincularMid_perm1234_iff]
  refine ⟨fun h ↦ ⟨fun i₁ i₂ i₃ h12 h23 ⟨ha, hb⟩ ↦ ?_, fun j₁ j₂ j₃ j₄ h12 h23 h34 hq ↦ ?_⟩, ?_⟩
  · refine h (embedL k i₁) (embedL k i₂) (embedL k i₃) k (by simpa) h23
      (Fin.lt_def.mpr i₃.isLt) ⟨by simpa, by simpa, ?_⟩
    rw [Fin.lt_def, val_skewMaxGlue_embedL, val_skewMaxGlue_eq]; have := (σL i₃).isLt; omega
  · exact h (embedR k j₁) (embedR k j₂) (embedR k j₃) (embedR k j₄)
      (by simpa) (by simp [h23]; omega) (by simpa) (by simpa)
  · rintro ⟨hL, hR⟩ i₁ i₂ i₃ i₄ h12 h23 h34 ⟨ha, hb, hc⟩
    have := i₁.isLt; have := i₂.isLt; have := i₃.isLt; have := i₄.isLt; rw [Fin.lt_def] at h12 h34
    by_cases hgt : k.val < i₁.val
    · have h2 : k.val < i₂.val := by omega
      have h3 : k.val < i₃.val := by omega
      have h4 : k.val < i₄.val := by omega
      have ha' : skewMaxGlue k σL σR (embedR k (unembedR k hgt)) <
          skewMaxGlue k σL σR (embedR k (unembedR k h2)) := by simpa using ha
      have hb' : skewMaxGlue k σL σR (embedR k (unembedR k h2)) <
          skewMaxGlue k σL σR (embedR k (unembedR k h3)) := by simpa using hb
      have hc' : skewMaxGlue k σL σR (embedR k (unembedR k h3)) <
          skewMaxGlue k σL σR (embedR k (unembedR k h4)) := by simpa using hc
      rw [lt_skewMaxGlue_embedR_iff] at ha' hb' hc'
      exact hR (unembedR k hgt) (unembedR k h2) (unembedR k h3) (unembedR k h4)
        (by rw [Fin.lt_def]; dsimp [unembedR]; omega) (by dsimp [unembedR]; omega)
        (by rw [Fin.lt_def]; dsimp [unembedR]; omega) ⟨ha', hb', hc'⟩
    · have hi₁_ge := (bounds_skewMaxGlue k σL σR i₁).1 (by omega)
      have hi₄_le : i₄.val ≤ k.val := by
        by_contra h4; have := (bounds_skewMaxGlue k σL σR i₄).2 (by omega)
        rw [Fin.lt_def] at ha hb hc; omega
      have h1 : i₁.val < k.val := by omega
      have h2 : i₂.val < k.val := by omega
      have h3 : i₃.val < k.val := by omega
      have ha' : skewMaxGlue k σL σR (embedL k ⟨i₁.val, h1⟩) <
          skewMaxGlue k σL σR (embedL k ⟨i₂.val, h2⟩) := ha
      have hb' : skewMaxGlue k σL σR (embedL k ⟨i₂.val, h2⟩) <
          skewMaxGlue k σL σR (embedL k ⟨i₃.val, h3⟩) := hb
      rw [lt_skewMaxGlue_embedL_iff] at ha' hb'
      exact hL ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ ⟨i₃.val, h3⟩ h12 h23 ⟨ha', hb'⟩
private theorem avoidsVincular123_skewMaxGlue_iff {m : ℕ} (k : Fin (m + 1))
    (τL : Equiv.Perm (Fin k.val)) (τR : Equiv.Perm (Fin (m - k.val))) :
    AvoidsVincular123 (skewMaxGlue k τL τR) ↔ AvoidsVincular123 τL ∧
      (∀ hk : 0 < k.val, (τL ⟨k.val - 1, Nat.sub_lt hk Nat.one_pos⟩).val = 0) ∧
      AvoidsVincular123 τR := by
  have hk_lt := k.isLt; constructor
  · intro h
    refine ⟨fun i₁ i₂ i₃ h12 h23 htr ↦
        h (embedL k i₁) (embedL k i₂) (embedL k i₃) (by simpa) h23 (by simpa),
      fun hk_pos ↦ ?_, fun j₁ j₂ j₃ h12 h23 htr ↦
        h (embedR k j₁) (embedR k j₂) (embedR k j₃)
          (by simpa) (by simp [h23]; omega) (by simpa)⟩
    let lastK : Fin k.val := ⟨k.val - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    by_contra hne0; have hpos : 0 < (τL lastK).val := Nat.pos_of_ne_zero hne0
    let x₀ : Fin k.val := τL.symm ⟨0, hk_pos⟩
    have hx₀ : (τL x₀).val = 0 := congrArg Fin.val (τL.apply_symm_apply ⟨0, hk_pos⟩)
    have hx₀_lt : x₀.val < k.val - 1 := by
      have hne : x₀ ≠ lastK := fun he ↦ by rw [he] at hx₀; omega
      have := x₀.isLt; have : x₀.val ≠ k.val - 1 := fun hv ↦ hne (Fin.ext hv); omega
    refine h (embedL k x₀) (embedL k lastK) k (Fin.lt_def.mpr hx₀_lt)
      (by dsimp [lastK]; omega) ⟨?_, ?_⟩
    · rw [lt_skewMaxGlue_embedL_iff, Fin.lt_def, hx₀]; exact hpos
    · rw [Fin.lt_def, val_skewMaxGlue_embedL, val_skewMaxGlue_eq]; have := (τL lastK).isLt; omega
  · rintro ⟨hL, h0, hR⟩ i₁ i₂ i₃ h12 h23 ⟨ha, hb⟩
    have := i₁.isLt; have := i₂.isLt; have := i₃.isLt; rw [Fin.lt_def] at h12
    by_cases hgt : k.val < i₁.val
    · have h2 : k.val < i₂.val := by omega
      have h3 : k.val < i₃.val := by omega
      have ha' : skewMaxGlue k τL τR (embedR k (unembedR k hgt)) <
          skewMaxGlue k τL τR (embedR k (unembedR k h2)) := by simpa using ha
      have hb' : skewMaxGlue k τL τR (embedR k (unembedR k h2)) <
          skewMaxGlue k τL τR (embedR k (unembedR k h3)) := by simpa using hb
      rw [lt_skewMaxGlue_embedR_iff] at ha' hb'
      exact hR (unembedR k hgt) (unembedR k h2) (unembedR k h3)
        (by rw [Fin.lt_def]; dsimp [unembedR]; omega) (by dsimp [unembedR]; omega) ⟨ha', hb'⟩
    · have hi₁_lt : i₁.val < k.val := by
        rcases lt_or_eq_of_le (show i₁.val ≤ k.val by omega) with hlt | heq
        · exact hlt
        · rw [show i₁ = k from Fin.ext heq, Fin.lt_def, val_skewMaxGlue_eq] at ha
          have := (skewMaxGlue k τL τR i₂).isLt; omega
      have hi₁_ge := (bounds_skewMaxGlue k τL τR i₁).1 hi₁_lt.le
      have hi₃_le : i₃.val ≤ k.val := by
        by_contra h3; have := (bounds_skewMaxGlue k τL τR i₃).2 (by omega)
        rw [Fin.lt_def] at ha hb; omega
      have hi₂_lt : i₂.val < k.val := by omega
      rcases lt_or_eq_of_le hi₃_le with hi₃_lt | hi₃_eq
      · have ha' : skewMaxGlue k τL τR (embedL k ⟨i₁.val, hi₁_lt⟩) <
            skewMaxGlue k τL τR (embedL k ⟨i₂.val, hi₂_lt⟩) := ha
        have hb' : skewMaxGlue k τL τR (embedL k ⟨i₂.val, hi₂_lt⟩) <
            skewMaxGlue k τL τR (embedL k ⟨i₃.val, hi₃_lt⟩) := hb
        rw [lt_skewMaxGlue_embedL_iff] at ha' hb'
        exact hL ⟨i₁.val, hi₁_lt⟩ ⟨i₂.val, hi₂_lt⟩ ⟨i₃.val, hi₃_lt⟩ h12 h23 ⟨ha', hb'⟩
      · have hk_pos : 0 < k.val := by omega
        have ha' : skewMaxGlue k τL τR (embedL k ⟨i₁.val, hi₁_lt⟩) <
            skewMaxGlue k τL τR (embedL k ⟨i₂.val, hi₂_lt⟩) := ha
        rw [lt_skewMaxGlue_embedL_iff, Fin.lt_def] at ha'
        have hlast : (⟨i₂.val, hi₂_lt⟩ : Fin k.val) =
            ⟨k.val - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ :=
          Fin.ext (show i₂.val = k.val - 1 by simp [hi₃_eq] at h23; omega)
        rw [hlast, h0 hk_pos] at ha'; exact Nat.not_lt_zero _ ha'
private def appendZeroMin {s : ℕ} (τ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr τ).trans (finSuccEquiv s).symm)
@[simp] private theorem appendZeroMin_castSucc {s : ℕ} (τ : Equiv.Perm (Fin s)) (x : Fin s) :
    appendZeroMin τ x.castSucc = (τ x).succ := by simp [appendZeroMin]
@[simp] private theorem appendZeroMin_last {s : ℕ} (τ : Equiv.Perm (Fin s)) :
    appendZeroMin τ (Fin.last s) = 0 := by simp [appendZeroMin]
private theorem appendZeroMin_injective (s : ℕ) : Function.Injective (@appendZeroMin s) :=
  fun τ₁ τ₂ h ↦ Equiv.ext fun x ↦ Fin.succ_injective s <| by
    simpa using congrArg (fun σ : Equiv.Perm (Fin (s + 1)) ↦ σ x.castSucc) h
private theorem exists_appendZeroMin {s : ℕ} {τL : Equiv.Perm (Fin (s + 1))}
    (h0 : τL (Fin.last s) = 0) : ∃ τ : Equiv.Perm (Fin s), τL = appendZeroMin τ := by
  let e : Equiv.Perm (Option (Fin s)) := finSuccEquivLast.symm.trans (τL.trans (finSuccEquiv s))
  have he0 : e none = none := by simp [e, h0]
  refine ⟨e.removeNone, Equiv.ext fun x ↦ ?_⟩
  cases x using Fin.lastCases with
  | last => simp [h0]
  | cast y =>
    have hne : e (some y) ≠ none := fun h ↦ Option.some_ne_none y (e.injective (h.trans he0.symm))
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
    have hr : some (e.removeNone y) = some z := (e.removeNone_some ⟨z, hz⟩).trans hz
    simp only [appendZeroMin, Equiv.trans_apply, finSuccEquivLast_castSucc,
      Equiv.optionCongr_apply, Option.map_some, hr]
    simpa [e] using congrArg (finSuccEquiv s).symm hz
private theorem avoids132_appendZeroMin_iff {s : ℕ} (τ : Equiv.Perm (Fin s)) :
    (appendZeroMin τ).AvoidsPattern PatternPerm.perm132 ↔
      τ.AvoidsPattern PatternPerm.perm132 := by
  simp only [Equiv.Perm.avoidsPattern_perm132_iff]; refine ⟨fun h a b c hab hbc h12 ↦ ?_, ?_⟩
  · exact h a.castSucc b.castSucc c.castSucc (by simpa) (by simpa) (by simpa)
  · intro h a b c hab hbc ⟨h1, h2⟩
    cases c using Fin.lastCases with
    | last => rw [appendZeroMin_last] at h1; exact Fin.not_lt_zero _ h1
    | cast c' =>
      have ha : a.val < s := by
        rw [Fin.lt_def] at hab hbc; exact lt_trans hab (lt_trans hbc c'.isLt)
      have hb : b.val < s := by rw [Fin.lt_def] at hbc; exact lt_trans hbc c'.isLt
      have ha_eq : a = (⟨a.val, ha⟩ : Fin s).castSucc := rfl
      have hb_eq : b = (⟨b.val, hb⟩ : Fin s).castSucc := rfl
      rw [ha_eq, appendZeroMin_castSucc] at h1
      rw [hb_eq, appendZeroMin_castSucc] at h2
      rw [appendZeroMin_castSucc] at h1 h2
      rw [ha_eq, hb_eq] at hab; rw [hb_eq] at hbc
      exact h ⟨a.val, ha⟩ ⟨b.val, hb⟩ c' (Fin.castSucc_lt_castSucc_iff.mp hab)
        (Fin.castSucc_lt_castSucc_iff.mp hbc)
        ⟨Fin.succ_lt_succ_iff.mp h1, Fin.succ_lt_succ_iff.mp h2⟩
private theorem avoidsVincular123_appendZeroMin_iff {s : ℕ} (τ : Equiv.Perm (Fin s)) :
    AvoidsVincular123 (appendZeroMin τ) ↔ AvoidsVincular123 τ := by
  refine ⟨fun h i₁ i₂ i₃ h12 h23 htr ↦
      h i₁.castSucc i₂.castSucc i₃.castSucc (by simpa) h23 (by simpa), ?_⟩
  intro h i₁ i₂ i₃ h12 h23 ⟨ha, hb⟩
  cases i₃ using Fin.lastCases with
  | last => rw [appendZeroMin_last] at hb; exact Fin.not_lt_zero _ hb
  | cast i₃' =>
    have h2 : i₂.val < s := by have := i₃'.isLt; simp at h23; omega
    have h1 : i₁.val < s := lt_trans (Fin.lt_def.mp h12) h2
    have h1_eq : i₁ = (⟨i₁.val, h1⟩ : Fin s).castSucc := rfl
    have h2_eq : i₂ = (⟨i₂.val, h2⟩ : Fin s).castSucc := rfl
    rw [h1_eq, appendZeroMin_castSucc] at ha
    rw [h2_eq, appendZeroMin_castSucc] at ha hb
    rw [appendZeroMin_castSucc] at hb
    rw [h1_eq, h2_eq] at h12
    exact h ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ i₃' (Fin.castSucc_lt_castSucc_iff.mp h12)
      (by simpa using h23) ⟨Fin.succ_lt_succ_iff.mp ha, Fin.succ_lt_succ_iff.mp hb⟩
private def bFinset (r : ℕ) : Finset (Equiv.Perm (Fin r)) :=
  Finset.univ.filter fun τ ↦ τ.AvoidsPattern PatternPerm.perm132 ∧ AvoidsVincular123 τ
private def bZeroLastFinset (s : ℕ) : Finset (Equiv.Perm (Fin (s + 1))) :=
  (bFinset (s + 1)).filter fun τL ↦ τL (Fin.last s) = 0
private theorem bZeroLastFinset_card (s : ℕ) :
    (bZeroLastFinset s).card = (bFinset s).card := by
  have himg : bZeroLastFinset s = (bFinset s).image appendZeroMin := by
    ext τL; simp only [bZeroLastFinset, bFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨h132, h123⟩, h0⟩; obtain ⟨τ, rfl⟩ := exists_appendZeroMin h0
      exact ⟨τ, ⟨(avoids132_appendZeroMin_iff τ).mp h132,
        (avoidsVincular123_appendZeroMin_iff τ).mp h123⟩, rfl⟩
    · rintro ⟨τ, ⟨h132, h123⟩, rfl⟩
      exact ⟨⟨(avoids132_appendZeroMin_iff τ).mpr h132,
        (avoidsVincular123_appendZeroMin_iff τ).mpr h123⟩, appendZeroMin_last τ⟩
  rw [himg, Finset.card_image_of_injective _ (appendZeroMin_injective s)]
private theorem bFinset_card_rec (q : ℕ) :
    (bFinset (q + 2)).card = (bFinset (q + 1)).card +
      ∑ j ∈ Finset.range (q + 1), (bFinset j).card * (bFinset (q - j)).card := by
  let S : Fin (q + 2) → Finset (Equiv.Perm (Fin (q + 2))) := fun k ↦
    ((Finset.univ ×ˢ bFinset (q + 1 - k.val)).image fun p ↦ skewMaxGlue k p.1 p.2).filter
      fun τ ↦ τ.AvoidsPattern PatternPerm.perm132 ∧ AvoidsVincular123 τ
  have hpart : bFinset (q + 2) = Finset.univ.biUnion S := by
    ext τ; simp only [bFinset, S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_image, Finset.mem_product, Prod.exists]; refine ⟨?_, fun ⟨_, _, h⟩ ↦ h⟩
    rintro ⟨h132, h123⟩; obtain ⟨k, τL, τR, rfl⟩ := exists_skewMaxGlue_of_avoids132 h132
    exact ⟨k, ⟨τL, τR, ⟨((avoids132_skewMaxGlue_iff k τL τR).mp h132).2,
      ((avoidsVincular123_skewMaxGlue_iff k τL τR).mp h123).2.2⟩, rfl⟩, h132, h123⟩
  have hpw : ((Finset.univ : Finset (Fin (q + 2))) : Set (Fin (q + 2))).PairwiseDisjoint S := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro τ h₁ h₂
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists] at h₁ h₂
    rcases h₁ with ⟨⟨τL₁, τR₁, _, rfl⟩, _⟩; rcases h₂ with ⟨⟨τL₂, τR₂, _, heq⟩, _⟩
    have hk := congrArg
      (fun σ : Equiv.Perm (Fin (q + 2)) ↦ σ.symm ⟨q + 1, Nat.lt_succ_self _⟩) heq
    rw [symm_top_skewMaxGlue, symm_top_skewMaxGlue] at hk; exact hne hk.symm
  have hS0 : (S 0).card = (bFinset (q + 1)).card := by
    have heq : S 0 = (Finset.univ ×ˢ bFinset (q + 1 - (0 : Fin (q + 2)).val)).image
        fun p ↦ skewMaxGlue 0 p.1 p.2 := by
      ext τ; simp only [S, bFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.exists]
      refine ⟨fun ⟨h, _⟩ ↦ h, ?_⟩; rintro ⟨τL, τR, ⟨hR132, hR123⟩, rfl⟩
      have hL132 : τL.AvoidsPattern PatternPerm.perm132 :=
        (Equiv.Perm.avoidsPattern_perm132_iff τL).mpr fun a ↦ a.elim0
      exact ⟨⟨τL, τR, ⟨hR132, hR123⟩, rfl⟩,
        (avoids132_skewMaxGlue_iff 0 τL τR).mpr ⟨hL132, hR132⟩,
        (avoidsVincular123_skewMaxGlue_iff 0 τL τR).mpr ⟨fun i₁ ↦ i₁.elim0, fun h ↦ by simp at h,
          hR123⟩⟩
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin (0 : Fin (q + 2)).val))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
    rw [heq, Finset.card_image_of_injective _ (skewMaxGlue_injective 0), Finset.card_product, hu,
      one_mul]; rfl
  have hSs : ∀ s : Fin (q + 1),
      (S s.succ).card = (bFinset s.val).card * (bFinset (q - s.val)).card := fun s ↦ by
    let P : Finset (Equiv.Perm (Fin s.succ.val) × Equiv.Perm (Fin (q + 1 - s.succ.val))) :=
      bZeroLastFinset s.val ×ˢ bFinset (q + 1 - s.succ.val)
    have heq : S s.succ = P.image fun p ↦ skewMaxGlue s.succ p.1 p.2 := by
      ext τ; simp only [S, P, bZeroLastFinset, bFinset, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨τL, τR, ⟨hR132, hR123⟩, rfl⟩, h132, h123⟩
        have hL132 := ((avoids132_skewMaxGlue_iff s.succ τL τR).mp h132).1
        obtain ⟨hL123, h0, _⟩ := (avoidsVincular123_skewMaxGlue_iff s.succ τL τR).mp h123
        exact ⟨τL, τR, ⟨⟨⟨hL132, hL123⟩, Fin.ext (h0 (Nat.succ_pos s.val))⟩, hR132, hR123⟩, rfl⟩
      · rintro ⟨τL, τR, ⟨⟨⟨hL132, hL123⟩, h0⟩, hR132, hR123⟩, rfl⟩
        exact ⟨⟨τL, τR, ⟨hR132, hR123⟩, rfl⟩,
          (avoids132_skewMaxGlue_iff s.succ τL τR).mpr ⟨hL132, hR132⟩,
          (avoidsVincular123_skewMaxGlue_iff s.succ τL τR).mpr
            ⟨hL123, fun _ ↦ congrArg Fin.val h0, hR123⟩⟩
    rw [heq, Finset.card_image_of_injective P (skewMaxGlue_injective s.succ), Finset.card_product,
      bZeroLastFinset_card, show q + 1 - s.succ.val = q - s.val by simp]
  rw [hpart, Finset.card_biUnion hpw, Fin.sum_univ_succ, hS0]
  congr 1; rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (bFinset j).card * (bFinset (q - j)).card)]
  exact Finset.sum_congr rfl fun s _ ↦ hSs s
private theorem bFinset_card (r : ℕ) : (bFinset r).card = Nat.motzkin r := by
  refine Nat.eq_motzkin_of_rec (f := fun n ↦ (bFinset n).card) ?_ ?_ bFinset_card_rec r
  · suffices bFinset 0 = Finset.univ by rw [this, Finset.card_univ]; simp
    ext τ; simp only [bFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨(Equiv.Perm.avoidsPattern_perm132_iff τ).mpr fun a ↦ a.elim0, fun i₁ ↦ i₁.elim0⟩
  · suffices bFinset 1 = Finset.univ by rw [this, Finset.card_univ]; simp
    ext τ; simp only [bFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨(Equiv.Perm.avoidsPattern_perm132_iff τ).mpr fun a b hab ↦ by omega,
      fun i₁ i₂ h12 ↦ by omega⟩
private def avoidsPermFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦
    σ.AvoidsVincularMid perm1234 ∧ σ.AvoidsPattern PatternPerm.perm132
private theorem avoidsPermFinset_card :
    ∀ n : ℕ, (avoidsPermFinset n).card = perfectLatticeCount n
  | 0 => by
    suffices avoidsPermFinset 0 = Finset.univ by
      rw [this, Finset.card_univ, perfectLatticeCount_zero]; simp
    ext σ; simp only [avoidsPermFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Equiv.Perm.avoidsVincularMid_zero σ perm1234,
      (Equiv.Perm.avoidsPattern_perm132_iff σ).mpr fun a ↦ a.elim0⟩
  | m + 1 => by
    let S : Fin (m + 1) → Finset (Equiv.Perm (Fin (m + 1))) := fun k ↦
      (bFinset k.val ×ˢ avoidsPermFinset (m - k.val)).image fun p ↦ skewMaxGlue k p.1 p.2
    have hpart : avoidsPermFinset (m + 1) = Finset.univ.biUnion S := by
      ext σ; simp only [avoidsPermFinset, bFinset, S, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨h1234, h132⟩
        obtain ⟨k, σL, σR, rfl⟩ := exists_skewMaxGlue_of_avoids132 h132
        obtain ⟨hL132, hR132⟩ := (avoids132_skewMaxGlue_iff k σL σR).mp h132
        obtain ⟨hL123, hR1234⟩ := (avoidsVincular1234_skewMaxGlue_iff k σL σR).mp h1234
        exact ⟨k, σL, σR, ⟨⟨hL132, hL123⟩, hR1234, hR132⟩, rfl⟩
      · rintro ⟨k, σL, σR, ⟨⟨hL132, hL123⟩, hR1234, hR132⟩, rfl⟩
        exact ⟨(avoidsVincular1234_skewMaxGlue_iff k σL σR).mpr ⟨hL123, hR1234⟩,
          (avoids132_skewMaxGlue_iff k σL σR).mpr ⟨hL132, hR132⟩⟩
    have hpw : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint S := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro σ h₁ h₂
      simp only [S, Finset.mem_image, Finset.mem_product, Prod.exists] at h₁ h₂
      rcases h₁ with ⟨σL₁, σR₁, _, rfl⟩; rcases h₂ with ⟨σL₂, σR₂, _, heq⟩
      have hk := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) ↦ τ.symm ⟨m, Nat.lt_succ_self m⟩) heq
      rw [symm_top_skewMaxGlue, symm_top_skewMaxGlue] at hk; exact hne hk.symm
    rw [hpart, Finset.card_biUnion hpw, perfectLatticeCount_succ_eq_sum_motzkin_mul,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.motzkin k * perfectLatticeCount (m - k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_image_of_injective _ (skewMaxGlue_injective k), Finset.card_product,
      bFinset_card, avoidsPermFinset_card (m - k.val)]

/-- For all `n ≥ 0`, `perfectLatticeCount n` (`a_n`, OEIS A005773) is the number of permutations
of `Fin n` avoiding both vincular patterns `1-23-4` (`Equiv.Perm.AvoidsVincularMid perm1234`) and
`1-3-2` (`Equiv.Perm.AvoidsPattern PatternPerm.perm132`). -/
theorem card_perm_avoidsVincularMid_perm1234_and_perm132 (n : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) //
        σ.AvoidsVincularMid perm1234 ∧ σ.AvoidsPattern PatternPerm.perm132} =
      perfectLatticeCount n := by
  rw [← avoidsPermFinset_card n, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end AvoidingPermutations

end Papers.arxiv_2610_00775
