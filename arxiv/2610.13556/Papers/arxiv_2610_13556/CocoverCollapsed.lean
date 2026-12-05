module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.CocoverChromatic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Singleton-Color Label Reduction and Collapsed Descriptions (`arXiv:2610.13556`, Sec. 5.4)

Formalizes **Lemma 5.7** and the collapsed type-description realizability
theory used in **Proposition 5.8** of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`):
1. `collapseSingletons` and `minProperDistWithProfile_eq_inf_collapseSingletons`: replacing all
   colors occurring at most once in both the source and target profiles by a common wildcard label
   `none` (`*`) preserves minimum Hamming distance to a proper coloring of the target profile.
2. `IsValidCollapsedDesc`, `IsProperCollapsedDesc`,
   `exists_properClassOf_iff_isProperCollapsedDesc`, and
   `minProperDistWithProfile_eq_inf_collapsedDesc`: realizability of collapsed descriptions by
   proper colorings on clique-complement covers and exact distance evaluation via `descriptionDist`.

## Main declarations

- `Papers.arxiv_2610_13556.collapseSingletons`,
  `Papers.arxiv_2610_13556.minProperDistWithProfile_eq_inf_collapseSingletons`: **Lemma 5.7**.
- `Papers.arxiv_2610_13556.IsValidCollapsedDesc`,
  `Papers.arxiv_2610_13556.IsProperCollapsedDesc`,
  `Papers.arxiv_2610_13556.exists_properClassOf_iff_isProperCollapsedDesc`,
  `Papers.arxiv_2610_13556.minProperDistWithProfile_eq_inf_collapsedDesc`: collapsed descriptions.

## Source correspondence & errata

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`),
  Sec. 5.4, Lemma 5.7 (, lines 1591–1617) and Proposition 5.8
  (, lines 1654–1669). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section SingletonReduction

/-- Replaces every color outside `J` by the common wildcard label `none` (`*`). -/
def collapseSingletons {V : Type*} {k : ℕ} (J : Finset (Fin k)) (w : V → Fin k) :
    V → Option (Fin k) :=
  fun v ↦ if w v ∈ J then some (w v) else none

lemma hammingDist_collapseSingletons_le {V : Type*} [Fintype V] {k : ℕ} (J : Finset (Fin k))
    (w y : V → Fin k) :
    hammingDist (collapseSingletons J w) (collapseSingletons J y) ≤ hammingDist w y := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  intro hwy; apply hv; dsimp only [collapseSingletons]; rw [hwy]

private lemma singleton_fiber_bij {V : Type*} [Fintype V] {k : ℕ} {J : Finset (Fin k)}
    {m : Fin k → ℕ} (hsing : ∀ c ∉ J, m c = 1) {w : V → Fin k} (hw : profile w = m) :
    let R := univ.filter fun v : V ↦ w v ∉ J
    let S := (univ : Finset (Fin k)) \ J
    Set.InjOn w (R : Set V) ∧ R.image w = S ∧ #R = #S := by
  intro R S
  have hfib : ∀ c ∈ S, #(univ.filter fun v : V ↦ w v = c) = 1 := fun c hc ↦ by
    rw [← profile_def, hw]; exact hsing c (mem_sdiff.mp hc).2
  have hinj : Set.InjOn w (R : Set V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hc1 := hfib (w v₁) (mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hv₁).2⟩)
    rw [Finset.card_eq_one] at hc1; rcases hc1 with ⟨v₀, hv₀⟩
    have hm1 : v₁ ∈ ({v₀} : Finset V) := hv₀ ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hm2 : v₂ ∈ ({v₀} : Finset V) := hv₀ ▸ mem_filter.mpr ⟨mem_univ _, heq.symm⟩
    exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
  have himg : R.image w = S := by
    ext c; simp only [R, S, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
    refine ⟨by rintro ⟨v, hvJ, rfl⟩; exact hvJ, fun hc ↦ ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hfib c (mem_sdiff.mpr ⟨mem_univ _, hc⟩)]; omega)
    have hvc : w v = c := (mem_filter.mp hv).2
    exact ⟨v, hvc.symm ▸ hc, hvc⟩
  exact ⟨hinj, himg, by rw [← himg, Finset.card_image_of_injOn hinj]⟩

/-- **Lemma 5.7 (, witness construction)**: Given `w` of profile `m` and
any proper coloring `y` of profile `m'`, reassigning singleton colors on `R_y` achieves
`hammingDist w y' = hammingDist (collapseSingletons J w) (collapseSingletons J y)`. -/
theorem exists_properClassOf_hammingDist_eq_collapseSingletons {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {J : Finset (Fin k)} {m m' : Fin k → ℕ}
    (hm_pos : ∀ c, 1 ≤ m c) (hm'_pos : ∀ c, 1 ≤ m' c)
    (hJ : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m' c → c ∈ J)
    {w : V → Fin k} (hw : profile w = m) {y : G.Coloring (Fin k)} (hy : y ∈ properClassOf G k m') :
    ∃ y' ∈ properClassOf G k m',
      hammingDist w y' = hammingDist (collapseSingletons J w) (collapseSingletons J y) := by
  classical
  have hsing_m : ∀ c ∉ J, m c = 1 := fun c hc ↦ by
    have := hm_pos c; have : ¬ (2 ≤ m c ∨ 2 ≤ m' c) := fun h ↦ hc (hJ c h); omega
  have hsing_m' : ∀ c ∉ J, m' c = 1 := fun c hc ↦ by
    have := hm'_pos c; have : ¬ (2 ≤ m c ∨ 2 ≤ m' c) := fun h ↦ hc (hJ c h); omega
  have hy_prof : profile (y : V → Fin k) = m' := (mem_properClassOf_iff G k m' y).mp hy
  let Rw : Finset V := univ.filter fun v ↦ w v ∉ J
  let Ry : Finset V := univ.filter fun v ↦ y v ∉ J
  let S : Finset (Fin k) := univ \ J
  obtain ⟨hw_inj, hw_img, _⟩ := singleton_fiber_bij hsing_m hw
  obtain ⟨_, _, hy_card⟩ := singleton_fiber_bij hsing_m' hy_prof
  let M : Finset V := Ry ∩ Rw
  have hMw_sub : M.image w ⊆ S :=
    (Finset.image_subset_image Finset.inter_subset_right).trans_eq hw_img
  have hcard_eq :
      Fintype.card (Ry \ M : Finset V) = Fintype.card (S \ M.image w : Finset (Fin k)) := by
    simp only [Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset hMw_sub,
      hy_card, Finset.card_image_of_injOn (hw_inj.mono Finset.inter_subset_right)]
  let φ := Fintype.equivOfCardEq hcard_eq
  let fn : V → Fin k := fun v ↦
    if hv : v ∈ Ry then
      if hvw : v ∈ Rw then w v
      else (φ ⟨v, mem_sdiff.mpr ⟨hv, fun hm ↦ hvw (mem_inter.mp hm).2⟩⟩).1
    else y v
  have hfn_Ry_mem : ∀ {v : V} (hv : v ∈ Ry), fn v ∈ S := fun {v} hv ↦ by
    dsimp only [fn]; simp only [hv, ↓reduceDIte]; split_ifs with hvw
    · exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hvw).2⟩
    · exact (mem_sdiff.mp (φ ⟨v, _⟩).2).1
  have hfn_Ry_inj : Set.InjOn fn (Ry : Set V) := by
    intro u hu v hv heq
    have hu' : u ∈ Ry := hu
    have hv' : v ∈ Ry := hv
    dsimp only [fn] at heq
    simp only [hu', hv', ↓reduceDIte] at heq
    by_cases huw : u ∈ Rw <;> by_cases hvw : v ∈ Rw
    · simp only [huw, hvw, ↓reduceDIte] at heq; exact hw_inj huw hvw heq
    · simp only [huw, hvw, ↓reduceDIte] at heq
      have hmem : w u ∈ M.image w := mem_image.mpr ⟨u, mem_inter.mpr ⟨hu', huw⟩, rfl⟩
      exact ((mem_sdiff.mp (φ ⟨v, _⟩).2).2 (heq ▸ hmem)).elim
    · simp only [huw, hvw, ↓reduceDIte] at heq
      have hmem : w v ∈ M.image w := mem_image.mpr ⟨v, mem_inter.mpr ⟨hv', hvw⟩, rfl⟩
      exact ((mem_sdiff.mp (φ ⟨u, _⟩).2).2 (heq ▸ hmem)).elim
    · simp only [huw, hvw, ↓reduceDIte] at heq
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
  have hfn_not_Ry : ∀ {v : V}, v ∉ Ry → fn v = y v ∧ fn v ∈ J := fun {v} hv ↦ by
    dsimp only [fn]; simp only [hv, ↓reduceDIte]
    exact ⟨trivial, by by_contra h; exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  let y' : G.Coloring (Fin k) := Coloring.mk fn fun {u v} huv hadj ↦ by
    by_cases hu : u ∈ Ry <;> by_cases hv : v ∈ Ry
    · exact huv.ne (hfn_Ry_inj hu hv hadj)
    · exact (mem_sdiff.mp (hfn_Ry_mem hu)).2 (hadj ▸ (hfn_not_Ry hv).2)
    · exact (mem_sdiff.mp (hfn_Ry_mem hv)).2 (hadj.symm ▸ (hfn_not_Ry hu).2)
    · rw [(hfn_not_Ry hu).1, (hfn_not_Ry hv).1] at hadj; exact y.valid huv hadj
  have hy'_prof : profile (y' : V → Fin k) = m' := by
    ext c; by_cases hcJ : c ∈ J
    · have hfilt : (univ.filter fun v : V ↦ fn v = c) = (univ.filter fun v : V ↦ y v = c) := by
        ext v; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_cases hv : v ∈ Ry
          · exact ((mem_sdiff.mp (hfn_Ry_mem hv)).2 (h ▸ hcJ)).elim
          · rwa [← (hfn_not_Ry hv).1]
        · have hv : v ∉ Ry := fun hm ↦ (mem_filter.mp hm).2 (h.symm ▸ hcJ)
          rw [(hfn_not_Ry hv).1]; exact h
      change #(univ.filter fun v : V ↦ fn v = c) = m' c
      rw [hfilt]; exact congrFun hy_prof c
    · have himg_Ry : Ry.image fn = S := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by rcases mem_image.mp hx with ⟨v, hv, rfl⟩; exact hfn_Ry_mem hv)
        (by rw [Finset.card_image_of_injOn hfn_Ry_inj, hy_card])
      have hcS : c ∈ S := mem_sdiff.mpr ⟨mem_univ _, hcJ⟩
      obtain ⟨v₀, hv₀_Ry, hv₀_eq⟩ := mem_image.mp (himg_Ry.symm ▸ hcS)
      have hfilt : (univ.filter fun v : V ↦ fn v = c) = {v₀} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hv₀_eq⟩
        by_cases hv : v ∈ Ry
        · exact hfn_Ry_inj hv hv₀_Ry (h.trans hv₀_eq.symm)
        · exact (hcJ (h ▸ (hfn_not_Ry hv).2)).elim
      change #(univ.filter fun v : V ↦ fn v = c) = m' c
      rw [hfilt, Finset.card_singleton, hsing_m' c hcJ]
  have hdist : hammingDist w (y' : V → Fin k) =
      hammingDist (collapseSingletons J w) (collapseSingletons J y) := by
    dsimp only [hammingDist]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    have hy'v : (y' : V → Fin k) v = fn v := rfl
    rw [hy'v]
    by_cases hwv : v ∈ Rw <;> by_cases hyv : v ∈ Ry
    · have hfn_eq : fn v = w v := by
        dsimp only [fn]; simp only [hyv, hwv, ↓reduceDIte]
      simp [collapseSingletons, hfn_eq, (mem_filter.mp hwv).2, (mem_filter.mp hyv).2]
    · have hw_nJ : w v ∉ J := (mem_filter.mp hwv).2
      have hyJ : y v ∈ J := (hfn_not_Ry hyv).1 ▸ (hfn_not_Ry hyv).2
      simp only [collapseSingletons, (hfn_not_Ry hyv).1, hw_nJ, hyJ, ↓reduceIte]
      exact ⟨fun _ ↦ by simp, fun _ h ↦ hw_nJ (h ▸ hyJ)⟩
    · have hw_J : w v ∈ J := by by_contra h; exact hwv (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hfn_nJ : fn v ∉ J := (mem_sdiff.mp (hfn_Ry_mem hyv)).2
      simp only [collapseSingletons, hw_J, (mem_filter.mp hyv).2, ↓reduceIte]
      exact ⟨fun _ ↦ by simp, fun _ h ↦ hfn_nJ (h ▸ hw_J)⟩
    · have hw_J : w v ∈ J := by by_contra h; exact hwv (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hyJ : y v ∈ J := (hfn_not_Ry hyv).1 ▸ (hfn_not_Ry hyv).2
      simp only [collapseSingletons, hw_J, hyJ, (hfn_not_Ry hyv).1, ↓reduceIte,
        ne_eq, Option.some.injEq]
  exact ⟨y', (mem_properClassOf_iff G k m' y').mpr hy'_prof, hdist⟩

/-- **Lemma 5.7**: When `m' ∈ feasibleProfilesOf G k` and `J` contains
all colors of multiplicity `≥ 2` in either `m` or `m'`, the minimum Hamming distance from `w` (of
profile `m`) to a proper coloring of profile `m'` equals the minimum Hamming distance between
their singleton-collapsed label maps. -/
theorem minProperDistWithProfile_eq_inf_collapseSingletons {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {J : Finset (Fin k)} {m m' : Fin k → ℕ}
    (hm_pos : ∀ c, 1 ≤ m c) (hm'_pos : ∀ c, 1 ≤ m' c)
    (hJ : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m' c → c ∈ J)
    {w : V → Fin k} (hw : profile w = m) (hm' : m' ∈ feasibleProfilesOf G k) :
    minProperDistWithProfile G k m' w =
      (properClassOf G k m').inf' (properClassOf_nonempty_of_mem_feasibleProfilesOf hm')
        (fun y ↦ hammingDist (collapseSingletons J w) (collapseSingletons J y)) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    obtain ⟨y', hy', hdist⟩ := exists_properClassOf_hammingDist_eq_collapseSingletons
      hm_pos hm'_pos hJ hw hy
    rw [← hdist]; exact minProperDistWithProfile_le w hy'
  · obtain ⟨y, hy, hy_dist⟩ := exists_properClassOf_hammingDist_eq hm' w
    rw [← hy_dist]
    exact (hammingDist_collapseSingletons_le J w y).trans'
      (Finset.inf'_le
        (fun z : G.Coloring (Fin k) ↦ hammingDist (collapseSingletons J w) (collapseSingletons J z))
        hy)

end SingletonReduction

section CollapsedDescriptions

/-- Count consistency for a collapsed description `C : WordDescription U (Option (Fin k))` with
non-wildcard label set `J` and profile `m'`. -/
def IsValidCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k)) (m' : Fin k → ℕ)
    (C : WordDescription U (Option (Fin k))) : Prop :=
  (∀ τ ∈ nonemptyTypes G U, ∑ l : Option (Fin k), C.counts τ l = typeSize G U τ) ∧
  (∀ τ ∉ nonemptyTypes G U, ∀ l : Option (Fin k), C.counts τ l = 0) ∧
  (∀ c ∈ J,
    #(univ.filter fun u : U ↦ C.core u = some c) +
      ∑ τ ∈ nonemptyTypes G U, C.counts τ (some c) = m' c) ∧
  (∀ c ∉ J, (∀ u : U, C.core u ≠ some c) ∧ ∀ τ : Finset V, C.counts τ (some c) = 0)

/-- Properness and count consistency for a collapsed description `C` on a clique-complement cover
`U` (`G.IsClique (Uᶜ : Set V)`): each individual color `c ∈ J` forms an independent set in `U`,
appears at most once in `Uᶜ`, and has outside types disjoint from its `U`-vertices. -/
def IsProperCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k)) (m' : Fin k → ℕ)
    (C : WordDescription U (Option (Fin k))) : Prop :=
  IsValidCollapsedDesc G U J m' C ∧
  ∀ c ∈ J,
    (∀ u₁ u₂ : U, C.core u₁ = some c → C.core u₂ = some c → ¬ G.Adj u₁.1 u₂.1) ∧
    (∑ τ ∈ nonemptyTypes G U, C.counts τ (some c)) ≤ 1 ∧
    (∀ τ ∈ nonemptyTypes G U, 1 ≤ C.counts τ (some c) → ∀ u : U, C.core u = some c → u.1 ∉ τ)

instance decidableIsValidCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) (C : WordDescription U (Option (Fin k))) :
    Decidable (IsValidCollapsedDesc G U J m' C) := by
  unfold IsValidCollapsedDesc; infer_instance

instance decidableIsProperCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) (C : WordDescription U (Option (Fin k))) :
    Decidable (IsProperCollapsedDesc G U J m' C) := by
  unfold IsProperCollapsedDesc; infer_instance

private lemma mem_nonemptyTypes_of_typeClass {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {τ : Finset V} {v : V}
    (hvτ : v ∈ typeClass G U τ) : τ ∈ nonemptyTypes G U :=
  mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (((mem_typeClass_iff G U τ v).mp hvτ).2 ▸ Finset.inter_subset_right), ⟨v, hvτ⟩⟩

private lemma descriptionOf_core_apply {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → L) (u : U) :
    (descriptionOf G U w).core u = w u.1 := rfl

private lemma descriptionOf_counts_apply {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → L) (τ : Finset V) (i : L) :
    (descriptionOf G U w).counts τ i = #((typeClass G U τ).filter fun v ↦ w v = i) := rfl

private lemma mem_vertexType_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (v u : V) :
    u ∈ vertexType G U v ↔ G.Adj v u ∧ u ∈ U := by
  change u ∈ G.neighborFinset v ∩ U ↔ _; simp

/-- Every valid collapsed description `C` is realized by some map `z : V → Option (Fin k)`. -/
lemma exists_word_of_isValidCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} {J : Finset (Fin k)}
    {m' : Fin k → ℕ} {C : WordDescription U (Option (Fin k))}
    (hvalid : IsValidCollapsedDesc G U J m' C) :
    ∃ z : V → Option (Fin k), descriptionOf G U z = C := by
  let Tok := fun τ : Finset V ↦ Σ l : Option (Fin k), Fin (C.counts τ l)
  let e_τ : ∀ τ ∈ nonemptyTypes G U, typeClass G U τ ≃ Tok τ := fun τ hτ ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe]; dsimp [Tok]; rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]; exact (hvalid.1 τ hτ).symm)
  let z : V → Option (Fin k) := fun v ↦
    if hvU : v ∈ U then C.core ⟨v, hvU⟩
    else
      have hvτ : v ∈ typeClass G U (vertexType G U v) :=
        (mem_typeClass_iff G U _ v).mpr ⟨hvU, rfl⟩
      (e_τ _ (mem_nonemptyTypes_of_typeClass G U hvτ) ⟨v, hvτ⟩).1
  refine ⟨z, ?_⟩
  ext u
  · rw [descriptionOf_core_apply]; simp [z, u.2]
  · rename_i l; rename' u => τ; rw [descriptionOf_counts_apply]
    by_cases hτ : τ ∈ nonemptyTypes G U
    · have hzv_eq : ∀ (v : V) (hvτ : v ∈ typeClass G U τ),
          z v = (e_τ τ hτ ⟨v, hvτ⟩).1 := fun v hvτ ↦ by
        obtain ⟨hvU, hτv⟩ := (mem_typeClass_iff G U τ v).mp hvτ
        dsimp only [z]; simp only [hvU, ↓reduceDIte]; subst hτv; rfl
      rw [← Fintype.card_fin (C.counts τ l), ← Finset.card_univ]
      refine Finset.card_bij
        (fun v hv ↦ ⟨(e_τ τ hτ ⟨v, (mem_filter.mp hv).1⟩).2.1, by
          have hvτ := (mem_filter.mp hv).1
          have hl : (e_τ τ hτ ⟨v, hvτ⟩).1 = l :=
            (hzv_eq v hvτ).symm.trans (mem_filter.mp hv).2
          simpa [hl] using (e_τ τ hτ ⟨v, hvτ⟩).2.2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        have hvτ1 := (mem_filter.mp hv₁).1; have hvτ2 := (mem_filter.mp hv₂).1
        have hl1 : (e_τ τ hτ ⟨v₁, hvτ1⟩).1 = l := (hzv_eq v₁ hvτ1).symm.trans (mem_filter.mp hv₁).2
        have hl2 : (e_τ τ hτ ⟨v₂, hvτ2⟩).1 = l := (hzv_eq v₂ hvτ2).symm.trans (mem_filter.mp hv₂).2
        have hval : ((e_τ τ hτ ⟨v₁, hvτ1⟩).2.1 : ℕ) = ((e_τ τ hτ ⟨v₂, hvτ2⟩).2.1 : ℕ) :=
          congrArg Fin.val heq
        have htok : e_τ τ hτ ⟨v₁, hvτ1⟩ = e_τ τ hτ ⟨v₂, hvτ2⟩ := by
          rcases h1 : e_τ τ hτ ⟨v₁, hvτ1⟩ with ⟨c1, j1⟩
          rcases h2 : e_τ τ hτ ⟨v₂, hvτ2⟩ with ⟨c2, j2⟩
          rw [h1] at hl1 hval; rw [h2] at hl2 hval; subst hl1 hl2; congr 1; ext; exact hval
        exact congrArg Subtype.val ((e_τ τ hτ).injective htok)
      · intro j _
        let v_sub : typeClass G U τ := (e_τ τ hτ).symm ⟨l, j⟩
        have hzv : z v_sub.1 = l := by
          rw [hzv_eq v_sub.1 v_sub.2]
          exact congrArg Sigma.fst ((e_τ τ hτ).apply_symm_apply ⟨l, j⟩)
        refine ⟨v_sub.1, mem_filter.mpr ⟨v_sub.2, hzv⟩, ?_⟩
        ext; exact congrArg (fun t : Tok τ ↦ t.2.1) ((e_τ τ hτ).apply_symm_apply ⟨l, j⟩)
    · rw [hvalid.2.1 τ hτ l, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun v hv ↦ hτ (mem_nonemptyTypes_of_typeClass G U (mem_filter.mp hv).1)

private lemma card_filter_eq_core_add_sum_types {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (z : V → L) (l : L) :
    #(univ.filter fun v : V ↦ z v = l) =
      #(univ.filter fun u : U ↦ (descriptionOf G U z).core u = l) +
        ∑ τ ∈ nonemptyTypes G U, (descriptionOf G U z).counts τ l := by
  have hpart : (univ : Finset V) = U ∪ (nonemptyTypes G U).biUnion (typeClass G U) := by
    rw [biUnion_nonemptyTypes]; ext v; simp
  have hdisj_U : Disjoint U ((nonemptyTypes G U).biUnion (typeClass G U)) := by
    rw [biUnion_nonemptyTypes]; exact disjoint_sdiff
  rw [hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj_U.mono (filter_subset _ _) (filter_subset _ _)),
    Finset.filter_biUnion, Finset.card_biUnion (fun τ₁ _ τ₂ _ hne ↦
      (typeClass_disjoint G U hne).mono (filter_subset _ _) (filter_subset _ _))]
  congr 1
  refine Finset.card_bij (fun v hv ↦ ⟨v, (mem_filter.mp hv).1⟩)
    (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u hu ↦ ⟨u.1, mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩, rfl⟩)

/-- Lifting any collapsed map `z : V → Option (Fin k)` whose description is valid to a
full-color word `w : V → Fin k` with `profile w = m` and `collapseSingletons J w = z`. -/
lemma exists_wordClass_of_collapsedMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} {J : Finset (Fin k)}
    {m : Fin k → ℕ} (hm_sum : ∑ c : Fin k, m c = Fintype.card V)
    (hsing_m : ∀ c ∉ J, m c = 1) {z : V → Option (Fin k)}
    (hvalid : IsValidCollapsedDesc G U J m (descriptionOf G U z)) :
    ∃ w : V → Fin k, profile w = m ∧ collapseSingletons J w = z := by
  have hz_some_card : ∀ c ∈ J, #(univ.filter fun v : V ↦ z v = some c) = m c := fun c hcJ ↦
    (card_filter_eq_core_add_sum_types G U z (some c)).trans (hvalid.2.2.1 c hcJ)
  have hz_not_J : ∀ v : V, ∀ c : Fin k, z v = some c → c ∈ J := by
    intro v c hzv; by_contra hcJ
    by_cases hvU : v ∈ U
    · exact (hvalid.2.2.2 c hcJ).1 ⟨v, hvU⟩ hzv
    · have hvτ : v ∈ typeClass G U (vertexType G U v) :=
        (mem_typeClass_iff G U _ v).mpr ⟨hvU, rfl⟩
      have hzero : #((typeClass G U (vertexType G U v)).filter fun w ↦ z w = some c) = 0 :=
        (hvalid.2.2.2 c hcJ).2 _
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
      exact hzero v (mem_filter.mpr ⟨hvτ, hzv⟩)
  let Rz : Finset V := univ.filter fun v ↦ z v = none
  let S : Finset (Fin k) := univ \ J
  have hRz_card : Fintype.card Rz = Fintype.card S := by
    simp only [Fintype.card_coe]
    have hsplit : #Rz + #(univ.filter fun v : V ↦ (z v).isSome) = Fintype.card V := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun v ↦ z v = none)
      have hnot : (univ.filter fun v : V ↦ ¬ z v = none) =
          univ.filter fun v : V ↦ (z v).isSome := by
        ext v; cases hzv : z v <;> simp [hzv]
      rwa [hnot, Finset.card_univ] at h
    have hsome_fib : #(univ.filter fun v : V ↦ (z v).isSome) = ∑ c ∈ J, m c := by
      have heq : (univ.filter fun v : V ↦ (z v).isSome) =
          J.biUnion fun c ↦ univ.filter fun v : V ↦ z v = some c := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        cases hzv : z v with
        | none => simp
        | some c => simp [hz_not_J v c hzv]
      rw [heq, Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        hne (Option.some.inj ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)))]
      exact Finset.sum_congr rfl fun c hcJ ↦ hz_some_card c hcJ
    have hsum_split : ∑ c ∈ J, m c + ∑ c ∈ S, m c = Fintype.card V := by
      rw [← hm_sum, ← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext c; simp
    have hS_sum : ∑ c ∈ S, m c = #S := by
      calc ∑ c ∈ S, m c = ∑ _c ∈ S, 1 :=
            Finset.sum_congr rfl fun c hc ↦ hsing_m c (mem_sdiff.mp hc).2
        _ = #S := by simp
    omega
  let ψ : Rz ≃ S := Fintype.equivOfCardEq hRz_card
  let w : V → Fin k := fun v ↦
    if hz : z v = none then (ψ ⟨v, mem_filter.mpr ⟨mem_univ _, hz⟩⟩).1
    else (z v).get (Option.ne_none_iff_isSome.mp hz)
  have hw_some : ∀ {v : V} {c : Fin k}, z v = some c → w v = c := fun {v c} hz ↦ by
    simp [w, hz]
  have hw_none : ∀ {v : V} (hz : z v = none),
      w v = (ψ ⟨v, mem_filter.mpr ⟨mem_univ _, hz⟩⟩).1 ∧ w v ∈ S := fun {v} hz ↦ by
    have h1 : w v = (ψ ⟨v, mem_filter.mpr ⟨mem_univ _, hz⟩⟩).1 := by simp [w, hz]
    exact ⟨h1, h1 ▸ (ψ _).2⟩
  have hw_prof : profile w = m := by
    ext c; by_cases hcJ : c ∈ J
    · have hfilt : (univ.filter fun v : V ↦ w v = c) = (univ.filter fun v : V ↦ z v = some c) := by
        ext v; simp only [mem_filter, mem_univ, true_and]
        cases hzv : z v with
        | none =>
          simp only [reduceCtorEq, iff_false]
          exact fun h ↦ (mem_sdiff.mp (hw_none hzv).2).2 (h ▸ hcJ)
        | some c' => simp [hw_some hzv]
      rw [profile_def, hfilt]; exact hz_some_card c hcJ
    · have hcS : c ∈ S := mem_sdiff.mpr ⟨mem_univ _, hcJ⟩
      let v₀ : V := (ψ.symm ⟨c, hcS⟩).1
      have hv₀_none : z v₀ = none := (mem_filter.mp (ψ.symm ⟨c, hcS⟩).2).2
      have hw_v₀ : w v₀ = c := by
        rw [(hw_none hv₀_none).1]; exact congrArg Subtype.val (ψ.apply_symm_apply ⟨c, hcS⟩)
      have hfilt : (univ.filter fun v : V ↦ w v = c) = {v₀} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hwc ↦ ?_, fun h ↦ h ▸ hw_v₀⟩
        cases hzv : z v with
        | some c' => rw [hw_some hzv] at hwc; exact (hcJ (hwc ▸ hz_not_J v c' hzv)).elim
        | none =>
          have h1 := (hw_none hzv).1.symm.trans (hwc.trans hw_v₀.symm)
          rw [(hw_none hv₀_none).1] at h1
          exact congrArg Subtype.val (ψ.injective (Subtype.ext h1))
      rw [profile_def, hfilt, Finset.card_singleton, hsing_m c hcJ]
  refine ⟨w, hw_prof, funext fun v ↦ ?_⟩
  dsimp only [collapseSingletons]
  cases hzv : z v with
  | some c => rw [hw_some hzv]; simp [hz_not_J v c hzv]
  | none => simp [(mem_sdiff.mp (hw_none hzv).2).2]

/-- Lifting a valid collapsed description `C` to a full-color word `w : V → Fin k` with
`profile w = m` and `descriptionOf G U (collapseSingletons J w) = C`. -/
theorem exists_wordClass_of_isValidCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} {J : Finset (Fin k)}
    {m : Fin k → ℕ} (hm_sum : ∑ c : Fin k, m c = Fintype.card V)
    (hsing_m : ∀ c ∉ J, m c = 1) {C : WordDescription U (Option (Fin k))}
    (hvalid : IsValidCollapsedDesc G U J m C) :
    ∃ w : V → Fin k, profile w = m ∧ descriptionOf G U (collapseSingletons J w) = C := by
  obtain ⟨z, rfl⟩ := exists_word_of_isValidCollapsedDesc G U hvalid
  obtain ⟨w, hp, hcol⟩ := exists_wordClass_of_collapsedMap G U hm_sum hsing_m hvalid
  exact ⟨w, hp, congrArg _ hcol⟩

/-- Every word `w` of profile `m` produces a valid collapsed description
`descriptionOf G U (collapseSingletons J w)`. -/
lemma isValidCollapsedDesc_of_profile {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} {J : Finset (Fin k)}
    {m : Fin k → ℕ} {w : V → Fin k} (hw : profile w = m) :
    IsValidCollapsedDesc G U J m (descriptionOf G U (collapseSingletons J w)) := by
  refine ⟨fun τ _ ↦ sum_descriptionOf_counts G U (collapseSingletons J w) τ,
    fun τ hτ l ↦ ?_, fun c hcJ ↦ ?_, fun c hcJ ↦ ⟨fun u h ↦ ?_, fun τ ↦ ?_⟩⟩
  · rw [descriptionOf_counts_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun v hv ↦ hτ (mem_nonemptyTypes_of_typeClass G U (mem_filter.mp hv).1)
  · rw [← card_filter_eq_core_add_sum_types G U (collapseSingletons J w) (some c)]
    have hfilt : (univ.filter fun v : V ↦ collapseSingletons J w v = some c) =
        univ.filter fun v : V ↦ w v = c := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      dsimp only [collapseSingletons]; split_ifs with hwu
      · simp
      · simp only [false_iff]; intro h; exact hwu (h ▸ hcJ)
    rw [hfilt]; exact congrFun hw c
  · rw [descriptionOf_core_apply] at h; dsimp only [collapseSingletons] at h
    split_ifs at h with hwu; cases Option.some.inj h; exact hcJ hwu
  · rw [descriptionOf_counts_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; have hcol := (mem_filter.mp hv).2
    dsimp only [collapseSingletons] at hcol; split_ifs at hcol with hwc
    cases Option.some.inj hcol; exact hcJ hwc

/-- Any word `w : V → Fin k` of profile `m'` whose singleton-collapsed description is proper
defines a proper coloring in `properClassOf G k m'`. -/
lemma coloring_of_isProperCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {k : ℕ} {J : Finset (Fin k)}
    {m' : Fin k → ℕ} (hsing_m' : ∀ c ∉ J, m' c = 1) {w : V → Fin k} (hw_prof : profile w = m')
    (hprop : IsProperCollapsedDesc G U J m' (descriptionOf G U (collapseSingletons J w))) :
    ∃ y ∈ properClassOf G k m', (y : V → Fin k) = w := by
  let y : G.Coloring (Fin k) := Coloring.mk w fun {u v} hadj heq ↦ by
    by_cases hwuJ : w u ∈ J
    · have hwvJ : w v ∈ J := heq ▸ hwuJ
      have hcol_u : collapseSingletons J w u = some (w u) := by simp [collapseSingletons, hwuJ]
      have hcol_v : collapseSingletons J w v = some (w u) := by
        simp [collapseSingletons, hwvJ, heq]
      obtain ⟨hU_ind, hW_one, hUW_disj⟩ := hprop.2 (w u) hwuJ
      by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
      · exact hU_ind ⟨u, huU⟩ ⟨v, hvU⟩ hcol_u hcol_v hadj
      · have hvτ : v ∈ typeClass G U (vertexType G U v) :=
          (mem_typeClass_iff G U _ v).mpr ⟨hvU, rfl⟩
        exact hUW_disj _ (mem_nonemptyTypes_of_typeClass G U hvτ)
          (Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvτ, hcol_v⟩⟩) ⟨u, huU⟩ hcol_u
          ((mem_vertexType_iff G U v u).mpr ⟨hadj.symm, huU⟩)
      · have huτ : u ∈ typeClass G U (vertexType G U u) :=
          (mem_typeClass_iff G U _ u).mpr ⟨huU, rfl⟩
        exact hUW_disj _ (mem_nonemptyTypes_of_typeClass G U huτ)
          (Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨huτ, hcol_u⟩⟩) ⟨v, hvU⟩ hcol_v
          ((mem_vertexType_iff G U u v).mpr ⟨hadj, hvU⟩)
      · have hbi : (∑ τ ∈ nonemptyTypes G U,
            #((typeClass G U τ).filter fun x ↦ collapseSingletons J w x = some (w u))) =
            #((univ \ U).filter fun x ↦ collapseSingletons J w x = some (w u)) := by
          rw [← biUnion_nonemptyTypes G U, Finset.filter_biUnion, Finset.card_biUnion]
          exact fun τ₁ _ τ₂ _ hne ↦
            (typeClass_disjoint G U hne).mono (filter_subset _ _) (filter_subset _ _)
        simp only [descriptionOf_counts_apply] at hW_one; rw [hbi] at hW_one
        have hm1 : u ∈ (univ \ U).filter fun x ↦ collapseSingletons J w x = some (w u) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, huU⟩, hcol_u⟩
        have hm2 : v ∈ (univ \ U).filter fun x ↦ collapseSingletons J w x = some (w u) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvU⟩, hcol_v⟩
        have hgt1 := Finset.one_lt_card.mpr ⟨u, hm1, v, hm2, hadj.ne⟩
        omega
    · have hmc1 : #(univ.filter fun x : V ↦ w x = w u) = 1 :=
        (congrFun hw_prof (w u)).trans (hsing_m' (w u) hwuJ)
      rw [Finset.card_eq_one] at hmc1; rcases hmc1 with ⟨x₀, hx₀⟩
      have h1 : u ∈ ({x₀} : Finset V) := hx₀ ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩
      have h2 : v ∈ ({x₀} : Finset V) := hx₀ ▸ mem_filter.mpr ⟨mem_univ _, heq.symm⟩
      exact hadj.ne ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
  exact ⟨y, (mem_properClassOf_iff G k m' y).mpr hw_prof, rfl⟩

/-- Realizability characterization: when `Uᶜ` is a clique and `m'` has singleton colors outside `J`,
a collapsed description `C` comes from a proper coloring `y ∈ properClassOf G k m'` if and only
if `IsProperCollapsedDesc G U J m' C`. -/
theorem exists_properClassOf_iff_isProperCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} {J : Finset (Fin k)} {m' : Fin k → ℕ}
    (hm'_sum : ∑ c : Fin k, m' c = Fintype.card V) (hsing_m' : ∀ c ∉ J, m' c = 1)
    (C : WordDescription U (Option (Fin k))) :
    (∃ y ∈ properClassOf G k m', descriptionOf G U (collapseSingletons J y) = C) ↔
      IsProperCollapsedDesc G U J m' C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_prof : profile (y : V → Fin k) = m' := (mem_properClassOf_iff G k m' y).mp hy
    refine ⟨isValidCollapsedDesc_of_profile G U hy_prof, fun c hcJ ↦ ?_⟩
    refine ⟨fun u₁ u₂ h1 h2 hadj ↦ ?_, ?_, fun τ hτ hcnt u hu hmem ↦ ?_⟩
    · rw [descriptionOf_core_apply] at h1 h2; dsimp only [collapseSingletons] at h1 h2
      split_ifs at h1 with hy1; split_ifs at h2 with hy2
      have heq1 : y u₁.1 = c := Option.some.inj h1
      have heq2 : y u₂.1 = c := Option.some.inj h2
      exact y.valid hadj (heq1.trans heq2.symm)
    · have hbi : (∑ τ ∈ nonemptyTypes G U,
          #((typeClass G U τ).filter fun v ↦ collapseSingletons J y v = some c)) =
          #((univ \ U).filter fun v ↦ collapseSingletons J y v = some c) := by
        rw [← biUnion_nonemptyTypes G U, Finset.filter_biUnion, Finset.card_biUnion]
        exact fun τ₁ _ τ₂ _ hne ↦
          (typeClass_disjoint G U hne).mono (filter_subset _ _) (filter_subset _ _)
      simp only [descriptionOf_counts_apply]; rw [hbi, Finset.card_le_one]
      intro v₁ hv1 v₂ hv2; by_contra hne
      obtain ⟨hv1U, hcol1⟩ := mem_filter.mp hv1; obtain ⟨hv2U, hcol2⟩ := mem_filter.mp hv2
      dsimp only [collapseSingletons] at hcol1 hcol2
      split_ifs at hcol1 with hy1; split_ifs at hcol2 with hy2
      have heq1 : y v₁ = c := Option.some.inj hcol1
      have heq2 : y v₂ = c := Option.some.inj hcol2
      exact y.valid (hclique (Set.mem_compl (mem_sdiff.mp hv1U).2)
        (Set.mem_compl (mem_sdiff.mp hv2U).2) hne)
        (heq1.trans heq2.symm)
    · rw [descriptionOf_counts_apply] at hcnt
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #((typeClass G U τ).filter
        fun v ↦ collapseSingletons J y v = some c))
      obtain ⟨hvτ, hcol⟩ := mem_filter.mp hv
      dsimp only [collapseSingletons] at hcol; split_ifs at hcol with hyv
      have heqv : y v = c := Option.some.inj hcol
      rw [descriptionOf_core_apply] at hu; dsimp only [collapseSingletons] at hu
      split_ifs at hu with hyu
      have hequ : y u.1 = c := Option.some.inj hu
      have hvt : vertexType G U v = τ := ((mem_typeClass_iff G U τ v).mp hvτ).2
      rw [← hvt, mem_vertexType_iff] at hmem
      exact y.valid hmem.1 (heqv.trans hequ.symm)
  · rintro ⟨hvalid, hprop⟩
    obtain ⟨w, hw_prof, hw_desc⟩ :=
      exists_wordClass_of_isValidCollapsedDesc G U hm'_sum hsing_m' hvalid
    have hprop_w : IsProperCollapsedDesc G U J m'
        (descriptionOf G U (collapseSingletons J w)) :=
      hw_desc.symm ▸ (⟨hvalid, hprop⟩ : IsProperCollapsedDesc G U J m' C)
    obtain ⟨y, hy, hy_eq⟩ := coloring_of_isProperCollapsedDesc hsing_m' hw_prof hprop_w
    exact ⟨y, hy, hy_eq ▸ hw_desc⟩

/-- Exact formula for `minProperDistWithProfile G k m' w` in terms of collapsed descriptions
(`Lemma 5.4` + `Lemma 5.7`). -/
theorem minProperDistWithProfile_eq_inf_collapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} {J : Finset (Fin k)} {m m' : Fin k → ℕ}
    (hm_pos : ∀ c, 1 ≤ m c) (hm'_pos : ∀ c, 1 ≤ m' c)
    (hm'_sum : ∑ c : Fin k, m' c = Fintype.card V)
    (hJ : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m' c → c ∈ J)
    {w : V → Fin k} (hw : profile w = m) (hm' : m' ∈ feasibleProfilesOf G k)
    (validC : Finset (WordDescription U (Option (Fin k))))
    (hvalidC : ∀ C, C ∈ validC ↔ IsProperCollapsedDesc G U J m' C) :
    ∃ hne : validC.Nonempty,
      minProperDistWithProfile G k m' w =
        validC.inf' hne fun C ↦
          descriptionDist G U (descriptionOf G U (collapseSingletons J w)) C := by
  have hsing_m' : ∀ c ∉ J, m' c = 1 := fun c hc ↦ by
    have := hm'_pos c; have : ¬ (2 ≤ m c ∨ 2 ≤ m' c) := fun h ↦ hc (hJ c h); omega
  have hmem_valid : ∀ y ∈ properClassOf G k m',
      descriptionOf G U (collapseSingletons J y) ∈ validC := fun y hy ↦
    (hvalidC _).mpr
      ((exists_properClassOf_iff_isProperCollapsedDesc hclique hm'_sum hsing_m' _).mp ⟨y, hy, rfl⟩)
  obtain ⟨y₀, hy₀⟩ := properClassOf_nonempty_of_mem_feasibleProfilesOf hm'
  refine ⟨⟨_, hmem_valid y₀ hy₀⟩, ?_⟩
  rw [minProperDistWithProfile_eq_inf_collapseSingletons hm_pos hm'_pos hJ hw hm']
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun C hC ↦ ?_
    obtain ⟨y, hy, hyC⟩ :=
      (exists_properClassOf_iff_isProperCollapsedDesc hclique hm'_sum hsing_m' C).mpr
        ((hvalidC C).mp hC)
    rw [descriptionDist_eq_inf G U (rfl : descriptionOf G U (collapseSingletons J w) = _) hyC]
    refine Finset.le_inf' _ _ fun z hz ↦ ?_
    have hprop_z : IsProperCollapsedDesc G U J m' (descriptionOf G U z) :=
      (mem_filter.mp hz).2.symm ▸ ((hvalidC C).mp hC)
    obtain ⟨w', hw'_prof, hw'_z⟩ := exists_wordClass_of_collapsedMap G U hm'_sum hsing_m' hprop_z.1
    obtain ⟨y', hy', hy'_eq⟩ :=
      coloring_of_isProperCollapsedDesc hsing_m' hw'_prof (hw'_z.symm ▸ hprop_z)
    rw [← hw'_z, ← hy'_eq]
    exact Finset.inf'_le
      (fun u : G.Coloring (Fin k) ↦ hammingDist (collapseSingletons J w) (collapseSingletons J u))
      hy'
  · refine Finset.le_inf' _ _ fun y hy ↦ (descriptionDist_le_hammingDist G U rfl rfl).trans'
      (Finset.inf'_le (fun C ↦ descriptionDist G U
        (descriptionOf G U (collapseSingletons J w)) C) (hmem_valid y hy))

end CollapsedDescriptions

end Papers.arxiv_2610_13556
