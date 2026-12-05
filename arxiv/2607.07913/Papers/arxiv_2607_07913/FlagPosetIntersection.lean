module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, Cole Kelson-Packer, "A
   majorization relation for a sum of two tensor products of positive semidefinite operators",
   arXiv:2607.07913, https://arxiv.org/abs/2607.07913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Order.UpperLower.Basic

/-!
# Steinberg's Flag Lemma, Poset Intersections, and Tensor-Product Subspace Dimension Bounds

This module formalizes the combinatorial and linear-algebraic intersection bounds in Section 3
(through Proposition 3.3) of `arXiv:2607.07913` under standard Lean axioms:

1. **Steinberg's simultaneous basis lemma** (`steinberg_completeFlags`,
   `steinberg_completeFlags_fin`, `steinberg_of_bases`): every pair of complete flags admits a
   common basis adapted to the first flag and, after a permutation, to the second flag.
2. **Lower-set and locally-permuted upper-set intersection bound**
   (`card_lower_inter_perm_upper_ge`): for a downward-closed set `Ω` and an upward-closed set `Υ`
   in a finite product of chains `∏ i, Fin (d i)` and coordinatewise permutations `ρ`,
   `|Ω ∩ Υ| ≤ |Ω ∩ (∏ i, ρ i)(Υ)|`.
3. **Tensor-product subspace intersection dimension bound**
   (`finrank_span_lower_inf_span_upper_ge`, `finrank_span_lower_inf_span_upper_ge_fin`): for two
   tensor-product bases of `⨂[𝔽] i, E i`, the intersection of the span of the `Ω`-indexed vectors
   of the first basis and the `Υ`-indexed vectors of the second basis has dimension at least
   `|Ω ∩ Υ|`.

## Main declarations

* `Papers.«arxiv-2607.07913».steinberg_completeFlags`,
  `Papers.«arxiv-2607.07913».steinberg_completeFlags_fin`,
  `Papers.«arxiv-2607.07913».steinberg_of_bases`: Steinberg's simultaneous basis lemma for pairs
  of complete flags and ordered bases over an arbitrary field.
* `Papers.«arxiv-2607.07913».sum_card_antitone_inter_monotone_le`,
  `Papers.«arxiv-2607.07913».card_lower_inter_perm_upper_ge`: cardinality lower bound for the
  intersection of a downward-closed set and a coordinatewise-permuted upward-closed set.
* `Papers.«arxiv-2607.07913».finrank_span_lower_inf_span_upper_ge`,
  `Papers.«arxiv-2607.07913».finrank_span_lower_inf_span_upper_ge_fin`: dimension lower bound for
  the intersection of spans of downward-closed and upward-closed tensor-product basis subsets.

## Source correspondence

* Lemma 3.1 `\label{lem: steinberg}` (`main.tex`, lines 202–205):
  `steinberg_completeFlags`, `steinberg_completeFlags_fin`, `steinberg_of_bases`.
* Proposition 3.2 `\label{prop: filter and ideal intersection}`
  (`main.tex`, lines 214–249): `card_lower_inter_perm_upper_ge`,
  `sum_card_antitone_inter_monotone_le`.
* Proposition 3.3 `\label{prop: dimensional bound}` (`main.tex`,
  lines 254–304): `finrank_span_lower_inf_span_upper_ge`,
  `finrank_span_lower_inf_span_upper_ge_fin`.
-/

open scoped TensorProduct

public section

namespace Papers.arxiv_2607_07913

/-! ### Section 1: Steinberg's Simultaneous Basis Lemma for Complete Flags -/

section Steinberg

private lemma finrank_span_image_lt {𝔽 E : Type*} [Field 𝔽] [AddCommGroup E] [Module 𝔽 E]
    {m : ℕ} {g : Fin m → E} (hg : LinearIndependent 𝔽 g) (i : Fin (m + 1)) :
    Module.finrank 𝔽 (Submodule.span 𝔽 (g '' {j : Fin m | j.val < i.val})) = i.val := by
  classical
  have hcomp :
      LinearIndependent 𝔽 (fun x : {j : Fin m // j.val < i.val} ↦ g x.1) :=
    hg.comp (fun x : {j : Fin m // j.val < i.val} ↦ x.1) Subtype.val_injective
  have hrange :
      Set.range (fun x : {j : Fin m // j.val < i.val} ↦ g x.1) =
        g '' {j : Fin m | j.val < i.val} := by
    ext v
    simp
  rw [← hrange, finrank_span_eq_card hcomp]
  have hcard :
      Fintype.card {j : Fin m // j.val < i.val} =
        (Finset.univ.filter (fun j : Fin m ↦ j.val < i.val)).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hbij :
      (Finset.univ.filter (fun j : Fin m ↦ j.val < i.val)).card =
        (Finset.range i.val).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ i.isLt)⟩, ?_, rfl⟩
      simp [hk]
  rw [hbij, Finset.card_range]

/-- Steinberg's simultaneous basis lemma for pairs of complete flags over an arbitrary field:
for any two complete flags `V` and `W` in an `m`-dimensional vector space `E` over `𝔽`, there
exist a basis `f` of `E` and a permutation `ρ` of `Fin m` such that each `V.subspace i` is the
span of `{f j | j < i}` and each `W.subspace i` is the span of `{f (ρ j) | j < i}`. -/
theorem steinberg_completeFlags {𝔽 E : Type*} [Field 𝔽] [AddCommGroup E] [Module 𝔽 E] {m : ℕ}
    (V W : Module.CompleteFlag 𝔽 m E) :
    ∃ (f : Module.Basis (Fin m) 𝔽 E) (ρ : Equiv.Perm (Fin m)),
      (∀ i : Fin (m + 1),
        V.subspace i = Submodule.span 𝔽 (f '' {j : Fin m | j.val < i.val})) ∧
      (∀ i : Fin (m + 1),
        W.subspace i = Submodule.span 𝔽 ((f ∘ ρ) '' {j : Fin m | j.val < i.val})) := by
  classical
  have _ : FiniteDimensional 𝔽 E := V.finiteDimensional_ambient
  let S : Fin m → Finset (Fin (m + 1)) := fun j ↦
    Finset.univ.filter (fun i ↦ ¬ (V.subspace i ⊓ W.subspace j.succ ≤ W.subspace j.castSucc))
  have hS_ne : ∀ j : Fin m, (S j).Nonempty := by
    intro j
    refine ⟨Fin.last m, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, V.subspace_last, top_inf_eq]
    exact not_le_of_gt (W.strictMono_subspace Fin.castSucc_lt_succ)
  let k : Fin m → Fin (m + 1) := fun j ↦ (S j).min' (hS_ne j)
  have hk_not_le : ∀ j : Fin m,
      ¬ (V.subspace (k j) ⊓ W.subspace j.succ ≤ W.subspace j.castSucc) := by
    intro j
    have hmem := Finset.min'_mem (S j) (hS_ne j)
    simpa [S] using hmem
  have hk_min : ∀ (j : Fin m) {i : Fin (m + 1)}, i < k j →
      V.subspace i ⊓ W.subspace j.succ ≤ W.subspace j.castSucc := by
    intro j i hi
    by_contra h
    have hmem : i ∈ S j := by simpa [S] using h
    exact not_le_of_gt hi (Finset.min'_le (S j) i hmem)
  have hk_ne_zero : ∀ j : Fin m, k j ≠ 0 := by
    intro j h0
    have h := hk_not_le j
    rw [h0, V.subspace_zero, bot_inf_eq] at h
    exact h bot_le
  let ρ₀ : Fin m → Fin m := fun j ↦ (k j).pred (hk_ne_zero j)
  have hρ₀_succ : ∀ j : Fin m, (ρ₀ j).succ = k j := fun j ↦ Fin.succ_pred (k j) (hk_ne_zero j)
  have hg_exists : ∀ j : Fin m,
      ∃ x : E, x ∈ V.subspace (ρ₀ j).succ ⊓ W.subspace j.succ ∧ x ∉ W.subspace j.castSucc := by
    intro j
    have h := hk_not_le j
    rw [← hρ₀_succ j] at h
    exact IsConcreteLE.not_le_iff_exists.mp h
  let g : Fin m → E := fun j ↦ Classical.choose (hg_exists j)
  have hgV : ∀ j : Fin m, g j ∈ V.subspace (ρ₀ j).succ := fun j ↦
    (Classical.choose_spec (hg_exists j)).1.1
  have hgW : ∀ j : Fin m, g j ∈ W.subspace j.succ := fun j ↦
    (Classical.choose_spec (hg_exists j)).1.2
  have hgW_not : ∀ j : Fin m, g j ∉ W.subspace j.castSucc := fun j ↦
    (Classical.choose_spec (hg_exists j)).2
  have hgV_not : ∀ j : Fin m, g j ∉ V.subspace (ρ₀ j).castSucc := by
    intro j hmem
    have hlt : (ρ₀ j).castSucc < k j := by
      rw [← hρ₀_succ j]
      exact Fin.castSucc_lt_succ
    exact hgW_not j (hk_min j hlt ⟨hmem, hgW j⟩)
  have hρ₀_not_lt : ∀ {j₁ j₂ : Fin m}, j₁ < j₂ → ρ₀ j₁ ≠ ρ₀ j₂ := by
    intro j₁ j₂ hlt heq
    set r := ρ₀ j₁
    have hcov := V.covBy_subspace_succ r
    have hle : V.subspace r.castSucc ⊔ (𝔽 ∙ g j₁) ≤ V.subspace r.succ :=
      sup_le (V.mono (Fin.castSucc_le_succ r))
        (Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hgV j₁))
    have hne : V.subspace r.castSucc ⊔ (𝔽 ∙ g j₁) ≠ V.subspace r.castSucc := by
      intro h
      have : g j₁ ∈ V.subspace r.castSucc := by
        rw [← h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      exact hgV_not j₁ this
    have hsup : V.subspace r.castSucc ⊔ (𝔽 ∙ g j₁) = V.subspace r.succ :=
      (hcov.eq_or_eq le_sup_left hle).resolve_left hne
    have hg2_mem : g j₂ ∈ V.subspace r.castSucc ⊔ (𝔽 ∙ g j₁) := by
      rw [hsup, heq]
      exact hgV j₂
    rcases Submodule.mem_sup.mp hg2_mem with ⟨v, hv, w, hw, hvw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hj_le : j₁.succ ≤ j₂.castSucc := by
      change j₁.val + 1 ≤ j₂.val
      exact hlt
    have hg1_W2c : g j₁ ∈ W.subspace j₂.castSucc := W.mono hj_le (hgW j₁)
    have hg1_W2s : g j₁ ∈ W.subspace j₂.succ := W.mono (Fin.castSucc_le_succ j₂) hg1_W2c
    have hv_W2s : v ∈ W.subspace j₂.succ := by
      have : v = g j₂ - c • g j₁ := eq_sub_of_add_eq hvw
      rw [this]
      exact (W.subspace j₂.succ).sub_mem (hgW j₂) ((W.subspace j₂.succ).smul_mem c hg1_W2s)
    have hv_W2c : v ∈ W.subspace j₂.castSucc := by
      have hlt2 : (ρ₀ j₂).castSucc < k j₂ := by
        rw [← hρ₀_succ j₂]
        exact Fin.castSucc_lt_succ
      have hv' : v ∈ V.subspace (ρ₀ j₂).castSucc := by simpa [r, heq] using hv
      exact hk_min j₂ hlt2 ⟨hv', hv_W2s⟩
    have hg2_W2c : g j₂ ∈ W.subspace j₂.castSucc := by
      rw [← hvw]
      exact (W.subspace j₂.castSucc).add_mem hv_W2c ((W.subspace j₂.castSucc).smul_mem c hg1_W2c)
    exact hgW_not j₂ hg2_W2c
  have hρ₀_inj : Function.Injective ρ₀ := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact absurd heq (hρ₀_not_lt h)
    · exact h
    · exact absurd heq.symm (hρ₀_not_lt h)
  let ρ : Equiv.Perm (Fin m) := Equiv.ofBijective ρ₀ (Finite.injective_iff_bijective.mp hρ₀_inj)
  have hρ_apply : ∀ j : Fin m, ρ j = ρ₀ j := fun _ ↦ rfl
  have hg_li : LinearIndependent 𝔽 g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let T : Finset (Fin m) := Finset.univ.filter (fun j ↦ c j ≠ 0)
    have hT : T.Nonempty := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, by simp [T, hj]⟩
    let j₀ : Fin m := T.max' hT
    have hj₀_ne : c j₀ ≠ 0 := by
      have hmem := Finset.max'_mem T hT
      simpa [T] using hmem
    have hrest : ∑ j ∈ Finset.univ.erase j₀, c j • g j ∈ W.subspace j₀.castSucc := by
      refine Submodule.sum_mem _ ?_
      intro j hj
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hj_mem : j ∈ T := by simp [T, hcj]
        have hj_le : j ≤ j₀ := Finset.le_max' T j hj_mem
        have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        have hj_lt : j < j₀ := lt_of_le_of_ne hj_le hj_ne
        have hsucc_le : j.succ ≤ j₀.castSucc := by
          change j.val + 1 ≤ j₀.val
          exact hj_lt
        exact (W.subspace j₀.castSucc).smul_mem (c j) (W.mono hsucc_le (hgW j))
    have hsplit : c j₀ • g j₀ + ∑ j ∈ Finset.univ.erase j₀, c j • g j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ c j • g j) (Finset.mem_univ j₀)]
      exact hc
    have hsmul : c j₀ • g j₀ ∈ W.subspace j₀.castSucc := by
      have : c j₀ • g j₀ = -(∑ j ∈ Finset.univ.erase j₀, c j • g j) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [this]
      exact (W.subspace j₀.castSucc).neg_mem hrest
    have hg0 : g j₀ ∈ W.subspace j₀.castSucc := by
      have := (W.subspace j₀.castSucc).smul_mem (c j₀)⁻¹ hsmul
      simpa [smul_smul, inv_mul_cancel₀ hj₀_ne] using this
    exact hgW_not j₀ hg0
  have hf_li : LinearIndependent 𝔽 (fun j : Fin m ↦ g (ρ.symm j)) :=
    hg_li.comp ρ.symm ρ.symm.injective
  have hf_span : ⊤ ≤ Submodule.span 𝔽 (Set.range (fun j : Fin m ↦ g (ρ.symm j))) := by
    have heq : Submodule.span 𝔽 (Set.range (fun j : Fin m ↦ g (ρ.symm j))) = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top
        (by rw [finrank_span_eq_card hf_li, Fintype.card_fin, finrank_top, V.finrank_ambient])
    rw [heq]
  let f : Module.Basis (Fin m) 𝔽 E := Module.Basis.mk hf_li hf_span
  have hf_apply : ∀ j : Fin m, f j = g (ρ.symm j) := fun j ↦ by
    simp [f]
  have hfρ : (⇑f ∘ ⇑ρ) = g := by
    funext j
    simp [hf_apply]
  refine ⟨f, ρ, ?_, ?_⟩
  · intro i
    have hle : Submodule.span 𝔽 (f '' {j : Fin m | j.val < i.val}) ≤ V.subspace i := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [hf_apply j]
      have hsucc : j.succ ≤ i := by
        change j.val + 1 ≤ i.val
        exact hj
      have hρ_eq : ρ₀ (ρ.symm j) = j := by
        rw [← hρ_apply, Equiv.apply_symm_apply]
      have hmem : g (ρ.symm j) ∈ V.subspace j.succ := by
        simpa [hρ_eq] using hgV (ρ.symm j)
      exact V.mono hsucc hmem
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_span_image_lt f.linearIndependent i, V.finrank_subspace i]
  · intro i
    rw [hfρ]
    have hle : Submodule.span 𝔽 (g '' {j : Fin m | j.val < i.val}) ≤ W.subspace i := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hsucc : j.succ ≤ i := by
        change j.val + 1 ≤ i.val
        exact hj
      exact W.mono hsucc (hgW j)
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_span_image_lt hg_li i, W.finrank_subspace i]

/-- Specialization of Steinberg's simultaneous basis lemma to complete flags in `Fin m → 𝔽`. -/
theorem steinberg_completeFlags_fin {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (V W : Module.CompleteFlag 𝔽 m (Fin m → 𝔽)) :
    ∃ (f : Module.Basis (Fin m) 𝔽 (Fin m → 𝔽)) (ρ : Equiv.Perm (Fin m)),
      (∀ i : Fin (m + 1),
        V.subspace i = Submodule.span 𝔽 (f '' {j : Fin m | j.val < i.val})) ∧
      (∀ i : Fin (m + 1),
        W.subspace i = Submodule.span 𝔽 ((f ∘ ρ) '' {j : Fin m | j.val < i.val})) :=
  steinberg_completeFlags V W

private lemma ofBasis_subspace_eq_span {𝔽 E : Type*} [Field 𝔽] [AddCommGroup E] [Module 𝔽 E]
    {m : ℕ} (b : Module.Basis (Fin m) 𝔽 E) (i : Fin (m + 1)) :
    (Module.CompleteFlag.ofBasis b).subspace i =
      Submodule.span 𝔽 (b '' {r : Fin m | r.val < i.val}) := by
  rw [Module.CompleteFlag.ofBasis_subspace]
  refine le_antisymm ?_ ?_
  · rw [b.flag_le_iff]
    intro r hr
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact b.self_mem_flag hr

private lemma image_lt_rev_succ {α : Type*} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    f '' {r : Fin m | r.val < j.rev.succ.val} = (f ∘ Fin.revPerm) '' {s : Fin m | j ≤ s} := by
  ext v
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ≤ j.rev := Nat.lt_succ_iff.mp hr
    exact ⟨r.rev, by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr hr', by simp⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.rev, Nat.lt_succ_iff.mpr (Fin.rev_le_rev.mpr hs), by simp⟩

/-- Basis-pair form of Steinberg's lemma: given two bases `α` and `β` of `E`, there exist a basis
`γ` and a permutation `ρ_tilde` matching all prefix spans of `α` and all suffix spans of `β`. -/
theorem steinberg_of_bases {𝔽 E : Type*} [Field 𝔽] [AddCommGroup E] [Module 𝔽 E] {m : ℕ}
    (α β : Module.Basis (Fin m) 𝔽 E) :
    ∃ (γ : Module.Basis (Fin m) 𝔽 E) (ρ_tilde : Equiv.Perm (Fin m)),
      (∀ j : Fin m,
        Submodule.span 𝔽 (α '' {r : Fin m | r ≤ j}) =
        Submodule.span 𝔽 (γ '' {r : Fin m | r ≤ j})) ∧
      (∀ j : Fin m,
        Submodule.span 𝔽 (β '' {r : Fin m | j ≤ r}) =
        Submodule.span 𝔽 ((γ ∘ ρ_tilde) '' {r : Fin m | j ≤ r})) := by
  let β_rev : Module.Basis (Fin m) 𝔽 E := β.reindex Fin.revPerm
  obtain ⟨γ, ρ, hV, hW⟩ :=
    steinberg_completeFlags (Module.CompleteFlag.ofBasis α) (Module.CompleteFlag.ofBasis β_rev)
  refine ⟨γ, Fin.revPerm.trans ρ, ?_, ?_⟩
  · intro j
    have h1 := hV j.succ
    rw [ofBasis_subspace_eq_span] at h1
    have hset : {r : Fin m | r.val < j.succ.val} = {r : Fin m | r ≤ j} := by
      ext r; exact Nat.lt_succ_iff
    simpa [hset] using h1
  · intro j
    have h2 := hW j.rev.succ
    rw [ofBasis_subspace_eq_span, image_lt_rev_succ, image_lt_rev_succ] at h2
    have hβ : (⇑β_rev ∘ ⇑Fin.revPerm) = ⇑β := by funext s; simp [β_rev]
    have hγ : ((⇑γ ∘ ⇑ρ) ∘ ⇑Fin.revPerm) = (⇑γ ∘ ⇑(Fin.revPerm.trans ρ)) := by funext s; simp
    rw [hβ, hγ] at h2
    exact h2

end Steinberg

/-! ### Section 2: Lower-Set and Locally-Permuted Upper-Set Intersection Bound -/

section PosetIntersection

private lemma card_inter_add_card_inter_le {α : Type*} [DecidableEq α]
    {A' A B B' : Finset α} (hA : A' ⊆ A) (hB : B ⊆ B') :
    (A' ∩ B').card + (A ∩ B).card ≤ (A' ∩ B).card + (A ∩ B').card := by
  have hinter : (A' ∩ B') ∩ (A ∩ B) = A' ∩ B := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨hxA', _⟩, ⟨_, hxB⟩⟩ ↦ ⟨hxA', hxB⟩,
      fun ⟨hxA', hxB⟩ ↦ ⟨⟨hxA', hB hxB⟩, ⟨hA hxA', hxB⟩⟩⟩
  have hunion : (A' ∩ B') ∪ (A ∩ B) ⊆ A ∩ B' := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with ⟨hxA', hxB'⟩ | ⟨hxA, hxB⟩
    · exact ⟨hA hxA', hxB'⟩
    · exact ⟨hxA, hB hxB⟩
  calc (A' ∩ B').card + (A ∩ B).card
      = ((A' ∩ B') ∪ (A ∩ B)).card + ((A' ∩ B') ∩ (A ∩ B)).card :=
        (Finset.card_union_add_card_inter _ _).symm
    _ = ((A' ∩ B') ∪ (A ∩ B)).card + (A' ∩ B).card := by rw [hinter]
    _ ≤ (A ∩ B').card + (A' ∩ B).card :=
        Nat.add_le_add_right (Finset.card_le_card hunion) _
    _ = (A' ∩ B).card + (A ∩ B').card := Nat.add_comm _ _

/-- Coordinate rearrangement inequality: for a decreasing sequence of finite sets `Ωs` and an
increasing sequence of finite sets `Υs`, permuting the indices of `Ωs` cannot decrease the sum of
intersection cardinalities. -/
theorem sum_card_antitone_inter_monotone_le {α : Type*} [DecidableEq α] {m : ℕ}
    (Ωs Υs : Fin m → Finset α) (hΩ : Antitone Ωs) (hΥ : Monotone Υs) (σ : Equiv.Perm (Fin m)) :
    ∑ j : Fin m, (Ωs j ∩ Υs j).card ≤ ∑ j : Fin m, (Ωs (σ j) ∩ Υs j).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfix : ∀ τ : Equiv.Perm (Fin (m + 1)), τ 0 = 0 →
        ∑ j : Fin (m + 1), (Ωs j ∩ Υs j).card ≤
          ∑ j : Fin (m + 1), (Ωs (τ j) ∩ Υs j).card := by
      intro τ hτ0
      have hτ_ne : ∀ j : Fin m, τ j.succ ≠ 0 := by
        intro j h
        have : j.succ = 0 := τ.injective (h.trans hτ0.symm)
        exact Fin.succ_ne_zero j this
      let τ₀ : Fin m → Fin m := fun j ↦ (τ j.succ).pred (hτ_ne j)
      have hτ₀_succ : ∀ j : Fin m, (τ₀ j).succ = τ j.succ := fun j ↦
        Fin.succ_pred (τ j.succ) (hτ_ne j)
      have hτ₀_inj : Function.Injective τ₀ := by
        intro j₁ j₂ h
        have hs : τ j₁.succ = τ j₂.succ := by
          rw [← hτ₀_succ j₁, ← hτ₀_succ j₂, h]
        exact Fin.succ_injective _ (τ.injective hs)
      let τ' : Equiv.Perm (Fin m) :=
        Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.mp hτ₀_inj)
      have hτ'_succ : ∀ j : Fin m, (τ' j).succ = τ j.succ := hτ₀_succ
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hτ0]
      refine Nat.add_le_add_left ?_ _
      have hanti : Antitone (fun j : Fin m ↦ Ωs j.succ) := fun a b hab ↦
        hΩ (Fin.succ_le_succ_iff.mpr hab)
      have hmono : Monotone (fun j : Fin m ↦ Υs j.succ) := fun a b hab ↦
        hΥ (Fin.succ_le_succ_iff.mpr hab)
      simpa [hτ'_succ] using ih (fun j ↦ Ωs j.succ) (fun j ↦ Υs j.succ) hanti hmono τ'
    by_cases h0 : σ 0 = 0
    · exact hfix σ h0
    · let k : Fin (m + 1) := σ.symm 0
      have hk_ne : k ≠ 0 := by
        intro hk
        have : σ 0 = 0 := by simpa [k, hk] using σ.apply_symm_apply 0
        exact h0 this
      let σ' : Equiv.Perm (Fin (m + 1)) := Equiv.swap (σ 0) 0 * σ
      have hσ'_zero : σ' 0 = 0 := by
        simp [σ', Equiv.Perm.mul_apply]
      have hσ'_k : σ' k = σ 0 := by
        simp [σ', k, Equiv.Perm.mul_apply]
      have hσ'_other : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ k → σ' j = σ j := by
        intro j hj0 hjk
        have h1 : σ j ≠ σ 0 := fun h ↦ hj0 (σ.injective h)
        have h2 : σ j ≠ 0 := fun h ↦ hjk (by simpa [k] using congrArg σ.symm h)
        simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hstep :
          ∑ j : Fin (m + 1), (Ωs (σ' j) ∩ Υs j).card ≤
            ∑ j : Fin (m + 1), (Ωs (σ j) ∩ Υs j).card := by
        have hsplit : ∀ f : Fin (m + 1) → ℕ,
            ∑ j : Fin (m + 1), f j =
              f 0 + f k + ∑ j ∈ (Finset.univ.erase 0).erase k, f j := by
          intro f
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ 0)]
          have hk_mem : k ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
            Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ f hk_mem, Nat.add_assoc]
        rw [hsplit (fun j ↦ (Ωs (σ' j) ∩ Υs j).card),
          hsplit (fun j ↦ (Ωs (σ j) ∩ Υs j).card)]
        have htail :
            ∑ j ∈ (Finset.univ.erase 0).erase k, (Ωs (σ' j) ∩ Υs j).card =
              ∑ j ∈ (Finset.univ.erase 0).erase k, (Ωs (σ j) ∩ Υs j).card := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hσ'_other j hj0 hjk]
        rw [htail]
        refine Nat.add_le_add_right ?_ _
        rw [hσ'_zero, hσ'_k, show σ k = 0 from σ.apply_symm_apply 0]
        have hswap := card_inter_add_card_inter_le
          (hΩ (Fin.zero_le (σ 0))) (hΥ (Fin.zero_le k))
        omega
      exact le_trans (hfix σ' hσ'_zero) hstep

/-- Lower-set and locally-permuted upper-set intersection bound: for a downward-closed set `Ω` and
an upward-closed set `Υ` in a finite product of chains `∏ i, Fin (d i)` and coordinatewise
permutations `ρ`, permuting `Υ` cannot decrease the intersection cardinality:
`|Ω ∩ Υ| ≤ |Ω ∩ (∏ i, ρ i)(Υ)|`. -/
theorem card_lower_inter_perm_upper_ge {n : ℕ} {d : Fin n → ℕ}
    (Ω Υ : Finset (∀ i : Fin n, Fin (d i)))
    (hΩ : IsLowerSet (Ω : Set (∀ i : Fin n, Fin (d i))))
    (hΥ : IsUpperSet (Υ : Set (∀ i : Fin n, Fin (d i))))
    (ρ : ∀ i : Fin n, Equiv.Perm (Fin (d i))) :
    (Ω ∩ Υ).card ≤ (Ω ∩ Υ.image (fun x i ↦ ρ i (x i))).card := by
  classical
  induction n with
  | zero =>
    have himg : Υ.image (fun x i ↦ ρ i (x i)) = Υ := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hxy : (fun i : Fin 0 ↦ ρ i (y i)) = y := funext (fun i ↦ Fin.elim0 i)
        simpa [hxy] using hy
      · intro hx
        exact ⟨x, hx, funext (fun i ↦ Fin.elim0 i)⟩
    rw [himg]
  | succ n ih =>
    let d' : Fin n → ℕ := fun i ↦ d i.castSucc
    let Ωs : Fin (d (Fin.last n)) → Finset (∀ i : Fin n, Fin (d' i)) := fun j ↦
      Finset.univ.filter (fun y ↦ Fin.snoc y j ∈ Ω)
    let Υs : Fin (d (Fin.last n)) → Finset (∀ i : Fin n, Fin (d' i)) := fun j ↦
      Finset.univ.filter (fun y ↦ Fin.snoc y j ∈ Υ)
    have hsnoc_le : ∀ {y₁ y₂ : ∀ i : Fin n, Fin (d' i)} {j₁ j₂ : Fin (d (Fin.last n))},
        y₁ ≤ y₂ → j₁ ≤ j₂ →
          (Fin.snoc y₁ j₁ : ∀ i : Fin (n + 1), Fin (d i)) ≤ Fin.snoc y₂ j₂ := by
      intro y₁ y₂ j₁ j₂ hy hj i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hj
      · intro k
        simpa using hy k
    have hΩs_lower : ∀ j, IsLowerSet (Ωs j : Set (∀ i : Fin n, Fin (d' i))) := by
      intro j y₂ y₁ hy hy₂
      simp only [Ωs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy₂ ⊢
      exact hΩ (hsnoc_le hy le_rfl) hy₂
    have hΥs_upper : ∀ j, IsUpperSet (Υs j : Set (∀ i : Fin n, Fin (d' i))) := by
      intro j y₁ y₂ hy hy₁
      simp only [Υs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy₁ ⊢
      exact hΥ (hsnoc_le hy le_rfl) hy₁
    have hΩs_anti : Antitone Ωs := by
      intro j₁ j₂ hj y hy
      simp only [Ωs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hΩ (hsnoc_le le_rfl hj) hy
    have hΥs_mono : Monotone Υs := by
      intro j₁ j₂ hj y hy
      simp only [Υs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hΥ (hsnoc_le le_rfl hj) hy
    have hcard_lhs :
        (Ω ∩ Υ).card = ∑ j : Fin (d (Fin.last n)), (Ωs j ∩ Υs j).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun x _ ↦ ⟨x (Fin.last n), Fin.init x⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_inter] at hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, Ωs, Υs,
          Finset.mem_filter, Fin.snoc_init_self]
        exact hx
      · intro x₁ _ x₂ _ h
        have hlast : x₁ (Fin.last n) = x₂ (Fin.last n) := congrArg Sigma.fst h
        have hinit : Fin.init x₁ = Fin.init x₂ := by
          simpa using congrArg Sigma.snd h
        rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hinit, hlast]
      · rintro ⟨j, y⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, Ωs, Υs,
          Finset.mem_filter] at h
        refine ⟨Fin.snoc y j, Finset.mem_inter.mpr h, ?_⟩
        ext
        · simp
        · simp [Fin.init_snoc]
    let ρ' : ∀ i : Fin n, Equiv.Perm (Fin (d' i)) := fun i ↦ ρ i.castSucc
    let σ : Equiv.Perm (Fin (d (Fin.last n))) := ρ (Fin.last n)
    have hcard_rhs :
        (Ω ∩ Υ.image (fun x i ↦ ρ i (x i))).card =
          ∑ j : Fin (d (Fin.last n)),
            (Ωs (σ j) ∩ (Υs j).image (fun y i ↦ ρ' i (y i))).card := by
      rw [← Finset.card_sigma]
      refine (Finset.card_bij
        (fun p _ ↦ (Fin.snoc p.2 (σ p.1) : ∀ i : Fin (n + 1), Fin (d i))) ?_ ?_ ?_).symm
      · rintro ⟨j, y⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, Ωs,
          Finset.mem_filter, Finset.mem_image, Υs] at hp
        rcases hp with ⟨hyΩ, w, hwΥ, rfl⟩
        refine Finset.mem_inter.mpr ⟨hyΩ, Finset.mem_image.mpr ⟨Fin.snoc w j, hwΥ, ?_⟩⟩
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [σ]
        · intro k
          simp [ρ']
      · rintro ⟨j₁, y₁⟩ _ ⟨j₂, y₂⟩ _ heq
        have hlast : σ j₁ = σ j₂ := by
          have := congrFun heq (Fin.last n)
          simpa using this
        have hj : j₁ = j₂ := σ.injective hlast
        have hy : y₁ = y₂ := by
          have := congrArg Fin.init heq
          simpa [Fin.init_snoc] using this
        subst hj
        subst hy
        rfl
      · intro x hx
        simp only [Finset.mem_inter, Finset.mem_image] at hx
        rcases hx with ⟨hxΩ, z, hzΥ, rfl⟩
        refine ⟨⟨z (Fin.last n), fun k ↦ ρ' k (Fin.init z k)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_inter, Ωs,
            Finset.mem_filter, Finset.mem_image, Υs]
          refine ⟨?_, Fin.init z, ?_, rfl⟩
          · have hsn : Fin.snoc (fun k ↦ ρ' k (Fin.init z k)) (σ (z (Fin.last n))) =
                (fun i ↦ ρ i (z i)) := by
              funext i
              refine Fin.lastCases ?_ ?_ i
              · simp [σ]
              · intro k
                simp [ρ', Fin.init]
            simpa [hsn] using hxΩ
          · simpa [Fin.snoc_init_self] using hzΥ
        · funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [σ]
          · intro k
            simp [ρ', Fin.init]
    rw [hcard_lhs, hcard_rhs]
    calc ∑ j : Fin (d (Fin.last n)), (Ωs j ∩ Υs j).card
        ≤ ∑ j : Fin (d (Fin.last n)), (Ωs (σ j) ∩ Υs j).card :=
          sum_card_antitone_inter_monotone_le Ωs Υs hΩs_anti hΥs_mono σ
      _ ≤ ∑ j : Fin (d (Fin.last n)),
            (Ωs (σ j) ∩ (Υs j).image (fun y i ↦ ρ' i (y i))).card := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact ih (Ωs (σ j)) (Υs j) (hΩs_lower (σ j)) (hΥs_upper j) ρ'

end PosetIntersection

/-! ### Section 3: Tensor-Product Subspace Intersection Dimension Bound -/

section DimensionalBound

private lemma repr_eq_zero_of_mem_span_image {𝔽 E ι : Type*} [Field 𝔽] [AddCommGroup E]
    [Module 𝔽 E] (b : Module.Basis ι 𝔽 E) {S : Set ι} {v : E}
    (hv : v ∈ Submodule.span 𝔽 (b '' S)) {r : ι} (hr : r ∉ S) :
    b.repr v r = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩
    have hne : r ≠ s := fun h ↦ hr (h ▸ hs)
    rw [b.repr_self, Finsupp.single_eq_of_ne hne]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private lemma tprod_mem_span_piTensorProduct {𝔽 : Type*} [Field 𝔽] {n : ℕ} {d : Fin n → ℕ}
    {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝔽 (E i)]
    (b : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (E i))
    (S : ∀ i : Fin n, Set (Fin (d i))) (u : ∀ i : Fin n, E i)
    (hu : ∀ i : Fin n, u i ∈ Submodule.span 𝔽 (b i '' S i)) :
    (⨂ₜ[𝔽] i, u i) ∈
      Submodule.span 𝔽 (Basis.piTensorProduct b '' {x : ∀ i, Fin (d i) | ∀ i, x i ∈ S i}) := by
  classical
  have hu_eq : u = fun i ↦ ∑ r : Fin (d i), (b i).repr (u i) r • b i r := by
    funext i
    exact ((b i).sum_repr (u i)).symm
  rw [hu_eq, MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ ?_
  intro x _
  rw [MultilinearMap.map_smul_univ]
  by_cases hx : ∀ i : Fin n, x i ∈ S i
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨x, hx, Basis.piTensorProduct_apply b x⟩
  · push Not at hx
    rcases hx with ⟨i₀, hi₀⟩
    have h0 : (b i₀).repr (u i₀) (x i₀) = 0 :=
      repr_eq_zero_of_mem_span_image (b i₀) (hu i₀) hi₀
    have hprod : (∏ i : Fin n, (b i).repr (u i) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    simp [hprod]

private lemma span_piTensorProduct_eq_of_closed {𝔽 : Type*} [Field 𝔽] {n : ℕ} {d : Fin n → ℕ}
    {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝔽 (E i)]
    (a c : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (E i))
    (C : ∀ i : Fin n, Fin (d i) → Set (Fin (d i)))
    (hrefl : ∀ (i : Fin n) (r : Fin (d i)), r ∈ C i r)
    (hspan : ∀ (i : Fin n) (j : Fin (d i)),
      Submodule.span 𝔽 (a i '' C i j) = Submodule.span 𝔽 (c i '' C i j))
    (U : Finset (∀ i : Fin n, Fin (d i)))
    (hU : ∀ ⦃y x : ∀ i : Fin n, Fin (d i)⦄, y ∈ U → (∀ i, x i ∈ C i (y i)) → x ∈ U) :
    Submodule.span 𝔽 (Basis.piTensorProduct a '' (U : Set _)) =
      Submodule.span 𝔽 (Basis.piTensorProduct c '' (U : Set _)) := by
  have hle : ∀ (u v : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (E i)),
      (∀ (i : Fin n) (j : Fin (d i)),
        Submodule.span 𝔽 (u i '' C i j) = Submodule.span 𝔽 (v i '' C i j)) →
      Submodule.span 𝔽 (Basis.piTensorProduct u '' (U : Set _)) ≤
        Submodule.span 𝔽 (Basis.piTensorProduct v '' (U : Set _)) := by
    intro u v hsp
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Basis.piTensorProduct_apply]
    have hu : ∀ i : Fin n, u i (y i) ∈ Submodule.span 𝔽 (v i '' C i (y i)) := by
      intro i
      rw [← hsp i (y i)]
      exact Submodule.subset_span ⟨y i, hrefl i (y i), rfl⟩
    have hmem := tprod_mem_span_piTensorProduct v (fun i ↦ C i (y i)) (fun i ↦ u i (y i)) hu
    exact Submodule.span_mono (Set.image_mono (fun x hx ↦ hU hy hx)) hmem
  exact le_antisymm (hle a c hspan) (hle c a (fun i j ↦ (hspan i j).symm))

private lemma span_image_inf_span_image_basis {𝔽 E ι : Type*} [Field 𝔽] [AddCommGroup E]
    [Module 𝔽 E] [DecidableEq ι] (B : Module.Basis ι 𝔽 E) (S T : Finset ι) :
    Submodule.span 𝔽 (B '' (S : Set ι)) ⊓ Submodule.span 𝔽 (B '' (T : Set ι)) =
      Submodule.span 𝔽 (B '' ((S ∩ T : Finset ι) : Set ι)) := by
  refine le_antisymm ?_ (le_inf (Submodule.span_mono (Set.image_mono (by simp)))
    (Submodule.span_mono (Set.image_mono (by simp))))
  intro v ⟨hvS, hvT⟩
  rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ ?_
  intro x hx
  have hne : B.repr v x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hxS : x ∈ S := by
    by_contra h
    exact hne (repr_eq_zero_of_mem_span_image B hvS h)
  have hxT : x ∈ T := by
    by_contra h
    exact hne (repr_eq_zero_of_mem_span_image B hvT h)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, Finset.mem_inter.mpr ⟨hxS, hxT⟩, rfl⟩)

private lemma finrank_span_image_finset_basis {𝔽 E ι : Type*} [Field 𝔽] [AddCommGroup E]
    [Module 𝔽 E] (B : Module.Basis ι 𝔽 E) (U : Finset ι) :
    Module.finrank 𝔽 (Submodule.span 𝔽 (B '' (U : Set ι))) = U.card := by
  have hcomp : LinearIndependent 𝔽 (fun x : {i : ι // i ∈ U} ↦ B x.1) :=
    B.linearIndependent.comp (fun x : {i : ι // i ∈ U} ↦ x.1) Subtype.val_injective
  have hrange : Set.range (fun x : {i : ι // i ∈ U} ↦ B x.1) = B '' (U : Set ι) := by
    ext v; simp
  rw [← hrange, finrank_span_eq_card hcomp, Fintype.card_coe]

/-- Tensor-product subspace intersection dimension bound: for any two tensor-product bases `α` and
`β` of `⨂[𝔽] i, E i`, a downward-closed set `Ω`, and an upward-closed set `Υ`, the intersection of
the subspace spanned by `{α_x | x ∈ Ω}` and the subspace spanned by `{β_x | x ∈ Υ}` has dimension
at least `|Ω ∩ Υ|`. -/
theorem finrank_span_lower_inf_span_upper_ge
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} {d : Fin n → ℕ}
    {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝔽 (E i)]
    (α β : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (E i))
    (Ω Υ : Finset (∀ i : Fin n, Fin (d i)))
    (hΩ : IsLowerSet (Ω : Set (∀ i : Fin n, Fin (d i))))
    (hΥ : IsUpperSet (Υ : Set (∀ i : Fin n, Fin (d i)))) :
    (Ω ∩ Υ).card ≤
      Module.finrank 𝔽
        ((Submodule.span 𝔽 (Basis.piTensorProduct α '' (Ω : Set _)) ⊓
          Submodule.span 𝔽 (Basis.piTensorProduct β '' (Υ : Set _))) :
          Submodule 𝔽 (⨂[𝔽] i, E i)) := by
  classical
  have hstein : ∀ i : Fin n,
      ∃ (γ : Module.Basis (Fin (d i)) 𝔽 (E i)) (ρ_tilde : Equiv.Perm (Fin (d i))),
        (∀ j : Fin (d i),
          Submodule.span 𝔽 (α i '' {r : Fin (d i) | r ≤ j}) =
            Submodule.span 𝔽 (γ '' {r : Fin (d i) | r ≤ j})) ∧
        (∀ j : Fin (d i),
          Submodule.span 𝔽 (β i '' {r : Fin (d i) | j ≤ r}) =
            Submodule.span 𝔽 ((γ ∘ ρ_tilde) '' {r : Fin (d i) | j ≤ r})) :=
    fun i ↦ steinberg_of_bases (α i) (β i)
  choose γ ρ_tilde hprefix hsuffix using hstein
  have hΩ_eq :
      Submodule.span 𝔽 (Basis.piTensorProduct α '' (Ω : Set _)) =
        Submodule.span 𝔽 (Basis.piTensorProduct γ '' (Ω : Set _)) :=
    span_piTensorProduct_eq_of_closed α γ (fun _ j ↦ {r | r ≤ j})
      (fun _ r ↦ show r ≤ r from le_rfl) hprefix Ω (fun _ _ hy hx ↦ hΩ hx hy)
  let γ' : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (E i) := fun i ↦
    (γ i).reindex (ρ_tilde i).symm
  have hγ'_apply : ∀ (i : Fin n) (r : Fin (d i)), γ' i r = γ i (ρ_tilde i r) := fun i r ↦ by
    simp [γ']
  have hsuf' : ∀ (i : Fin n) (j : Fin (d i)),
      Submodule.span 𝔽 (β i '' {r : Fin (d i) | j ≤ r}) =
        Submodule.span 𝔽 (γ' i '' {r : Fin (d i) | j ≤ r}) := by
    intro i j
    rw [hsuffix i j]
    congr 1; ext v; simp [hγ'_apply]
  have hΥ_eq :
      Submodule.span 𝔽 (Basis.piTensorProduct β '' (Υ : Set _)) =
        Submodule.span 𝔽
          (Basis.piTensorProduct γ ''
            ((Υ.image (fun x i ↦ ρ_tilde i (x i)) : Finset _) : Set _)) := by
    rw [span_piTensorProduct_eq_of_closed β γ' (fun _ j ↦ {r | j ≤ r})
      (fun _ r ↦ show r ≤ r from le_rfl) hsuf' Υ (fun _ _ hz hx ↦ hΥ hx hz)]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ ρ_tilde i (x i), ⟨x, hx, rfl⟩, ?_⟩
      rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
      congr 1; funext i; exact (hγ'_apply i (x i)).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
      congr 1; funext i; exact hγ'_apply i (x i)
  rw [hΩ_eq, hΥ_eq, span_image_inf_span_image_basis (Basis.piTensorProduct γ),
    finrank_span_image_finset_basis (Basis.piTensorProduct γ)]
  exact card_lower_inter_perm_upper_ge Ω Υ hΩ hΥ ρ_tilde

/-- Specialization of the tensor-product subspace intersection dimension bound to tensor products
of coordinate spaces `⨂[𝔽] i, (Fin (d i) → 𝔽)`. -/
theorem finrank_span_lower_inf_span_upper_ge_fin
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} {d : Fin n → ℕ}
    (α β : ∀ i : Fin n, Module.Basis (Fin (d i)) 𝔽 (Fin (d i) → 𝔽))
    (Ω Υ : Finset (∀ i : Fin n, Fin (d i)))
    (hΩ : IsLowerSet (Ω : Set (∀ i : Fin n, Fin (d i))))
    (hΥ : IsUpperSet (Υ : Set (∀ i : Fin n, Fin (d i)))) :
    (Ω ∩ Υ).card ≤
      Module.finrank 𝔽
        ((Submodule.span 𝔽 (Basis.piTensorProduct α '' (Ω : Set _)) ⊓
          Submodule.span 𝔽 (Basis.piTensorProduct β '' (Υ : Set _))) :
          Submodule 𝔽 (⨂[𝔽] i, (Fin (d i) → 𝔽))) :=
  finrank_span_lower_inf_span_upper_ge α β Ω Υ hΩ hΥ

end DimensionalBound

end Papers.arxiv_2607_07913
