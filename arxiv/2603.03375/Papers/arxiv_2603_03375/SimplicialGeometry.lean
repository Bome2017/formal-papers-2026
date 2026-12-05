module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Simplex Category, (Co)Simplicial Objects, and Geometric Realization (Sections 2.4–2.5)

Formalizes Sections 2.4–2.5 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `simplexCategory_obj_eq_mk`, `faceMap_apply_lt`, `faceMap_apply_ge`, `degeneracyMap_apply_le`,
  `degeneracyMap_apply_gt`, `simplex_factorisation_exists_unique`: simplex category face and
  degeneracy maps and unique epi-mono factorisation.
* `SimplicialObj`, `CosimplicialObj`, `simplicial_δ_comp_δ`, `simplicial_σ_comp_σ`,
  `simplicial_δ_comp_σ_cases`: simplicial and cosimplicial identities.
* `topSimplexHomeoSubtype`, `topFaceMap`, `topDegeneracyMap`, `toTop₀_obj_eq`,
  `geomRealizationAdjSing`, `toTopNatIsoGeomQuotient`: topological standard simplices, geometric
  realization adjunction, and explicit quotient-coequalizer isomorphism.

## Source correspondence

* `Def:Simplex`, `Def:FaceDeg`, `prop:factorisation-simplex`, `Def:SimplicialObject`,
  `Rem:SimpCoSimpRelations` (`sections/Preliminaries.tex:282–362`)
* `Def:TopSimplex`, `Def:G`, `Def:TopRe`, `Lem:GeomCoeq` (`sections/Preliminaries.tex:367–484`)

## Formalization Notes

* `Def:TopRe` (`sections/Preliminaries.tex:458`): states that the singular nerve `Sing` is the
  left adjoint of geometric realization `Geom` (`| - |`) rather than its right adjoint;
  formalized as `geomRealizationAdjSing` (`| - | ⊣ Sing`) with counterexample
  `erratum12_sing_not_leftAdjoint` in `ErrataWitnesses.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

universe u v

open CategoryTheory Convexity Opposite
open scoped Simplicial

section SimplexCategoryAndFactorisation

/-! ## Section 2.4: The Simplex Category, Face/Degeneracy Maps, and Factorisation -/

/-- Every object of `SimplexCategory` is `[n] = ⦋n⦌` for `n = x.len : ℕ` (`Def:Simplex`). -/
theorem simplexCategory_obj_eq_mk (x : SimplexCategory) : ⦋x.len⦌ = x := SimplexCategory.mk_len x

/-- Morphisms `⦋m⦌ ⟶ ⦋n⦌` in `Δ` identify with `Fin (m + 1) →o Fin (n + 1)` (`Def:Simplex`). -/
def simplexHomOrderHomEquiv (m n : ℕ) : (⦋m⦌ ⟶ ⦋n⦌) ≃ (Fin (m + 1) →o Fin (n + 1)) :=
  SimplexCategory.homEquivOrderHom

/-- On `k < i`, `δ^{n+1}_i(k) = k` (`Def:FaceDeg`). -/
theorem faceMap_apply_lt {n : ℕ} {i : Fin (n + 2)} {k : Fin (n + 1)} (h : (k : ℕ) < (i : ℕ)) :
    (SimplexCategory.δ i).toOrderHom k = k.castSucc := Fin.succAbove_of_castSucc_lt i k h

/-- On `i ≤ k`, `δ^{n+1}_i(k) = k + 1` (`Def:FaceDeg`). -/
theorem faceMap_apply_ge {n : ℕ} {i : Fin (n + 2)} {k : Fin (n + 1)} (h : (i : ℕ) ≤ (k : ℕ)) :
    (SimplexCategory.δ i).toOrderHom k = k.succ := Fin.succAbove_of_le_castSucc i k h

/-- Piecewise formula for `δ^{n+1}_i : ⦋n⦌ ⟶ ⦋n + 1⦌` (`Def:FaceDeg`). -/
theorem faceMap_val_eq {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom k : ℕ) =
      if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  rcases lt_or_ge (k : ℕ) (i : ℕ) with h | h
  · simp only [h, ↓reduceIte]; exact congrArg Fin.val (faceMap_apply_lt h)
  · simp only [not_lt.mpr h, ↓reduceIte]; exact congrArg Fin.val (faceMap_apply_ge h)

/-- On `k ≤ j`, `σ^n_j(k) = k` (`Def:FaceDeg`). -/
theorem degeneracyMap_apply_le {n : ℕ} {j : Fin (n + 1)} {k : Fin (n + 2)} (h : k ≤ j.castSucc) :
    (SimplexCategory.σ j).toOrderHom k =
      k.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt h (Fin.castSucc_lt_last j))) :=
  Fin.predAbove_of_le_castSucc j k h

/-- On `j < k`, `σ^n_j(k) = k - 1` (`Def:FaceDeg`). -/
theorem degeneracyMap_apply_gt {n : ℕ} {j : Fin (n + 1)} {k : Fin (n + 2)} (h : j.castSucc < k) :
    (SimplexCategory.σ j).toOrderHom k = k.pred (Fin.ne_zero_of_lt h) :=
  Fin.predAbove_of_castSucc_lt j k h

/-- Piecewise formula for `σ^n_j : ⦋n + 1⦌ ⟶ ⦋n⦌` (`Def:FaceDeg`). -/
theorem degeneracyMap_val_eq {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ((SimplexCategory.σ j).toOrderHom k : ℕ) =
      if (k : ℕ) ≤ (j : ℕ) then (k : ℕ) else (k : ℕ) - 1 := by
  rcases le_or_gt (k : ℕ) (j : ℕ) with h | h
  · simp only [h, ↓reduceIte]; exact congrArg Fin.val (degeneracyMap_apply_le (Fin.le_def.mpr h))
  · simp only [not_le.mpr h, ↓reduceIte]
    exact congrArg Fin.val (degeneracyMap_apply_gt (Fin.lt_def.mpr h))

/-- Composite `σ^{k}_{j_1} ∘ ⋯ ∘ σ^{n-1}_{j_s} : ⦋n⦌ ⟶ ⦋k⦌` (`prop:factorisation-simplex`). -/
def degeneracyComposite {n k : ℕ} (js : List ℕ) (h : k + js.length = n) : ⦋n⦌ ⟶ ⦋k⦌ :=
  match js with
  | [] => eqToHom (congrArg SimplexCategory.mk h.symm)
  | j :: js => degeneracyComposite js (by simp only [List.length_cons] at h; omega) ≫
      SimplexCategory.σ (Fin.ofNat (k + 1) j)

/-- Composite `δ^{m}_{i_1} ∘ ⋯ ∘ δ^{k+1}_{i_r} : ⦋k⦌ ⟶ ⦋m⦌` (`prop:factorisation-simplex`). -/
def faceComposite {k m : ℕ} (is : List ℕ) (h : k + is.length = m) : ⦋k⦌ ⟶ ⦋m⦌ :=
  match m, is, h with
  | _, [], h => eqToHom (congrArg SimplexCategory.mk h)
  | 0, _ :: _, h => False.elim (by simp only [List.length_cons] at h; omega)
  | m + 1, i :: is, h => faceComposite is (by simp only [List.length_cons] at h; omega) ≫
      SimplexCategory.δ (Fin.ofNat (m + 2) i)

private abbrev finAt (n k : ℕ) (hk : k < n + 1) : Fin (n + 1) := ⟨k, hk⟩

private lemma toOrderHom_mono_nat {n k : ℕ} (f : ⦋n⦌ ⟶ ⦋k⦌) {a b : ℕ} (ha : a < n + 1)
    (hb : b < n + 1) (hab : a ≤ b) : (f.toOrderHom (finAt n a ha) : ℕ) ≤
      (f.toOrderHom (finAt n b hb) : ℕ) := f.toOrderHom.monotone (Fin.mk_le_mk.mpr hab)

private lemma degeneracyComposite_epi {n k : ℕ} (js : List ℕ) (h : k + js.length = n) :
    Epi (degeneracyComposite js h) := by
  induction js generalizing k with
  | nil => unfold degeneracyComposite; infer_instance
  | cons _ js ih =>
    unfold degeneracyComposite
    have := ih (k := k + 1) (by simp only [List.length_cons] at h; omega); exact epi_comp _ _

private lemma faceComposite_mono {k m : ℕ} (is : List ℕ) (h : k + is.length = m) :
    Mono (faceComposite is h) := by
  induction is generalizing m with
  | nil => unfold faceComposite; infer_instance
  | cons _ is ih =>
    cases m with
    | zero => simp only [List.length_cons] at h; omega
    | succ m =>
      unfold faceComposite
      have := ih (m := m) (by simp only [List.length_cons] at h; omega); exact mono_comp _ _

private def omittedSet {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : Set ℕ :=
  { i | i ≤ m ∧ ∀ x : Fin (n + 1), (f.toOrderHom x : ℕ) ≠ i }

private def repeatedSet {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : Set ℕ :=
  { j | ∃ hj : j + 1 ≤ n,
    f.toOrderHom (finAt n j (by omega)) = f.toOrderHom (finAt n (j + 1) (by omega)) }

private lemma omittedSet_comp_of_epi {n k m : ℕ} (e : ⦋n⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋m⦌)
    [he_inst : Epi e] : omittedSet (e ≫ d) = omittedSet d := by
  have he := SimplexCategory.epi_iff_surjective.mp he_inst; ext i; simp only [omittedSet,
    Set.mem_ofPred_eq, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, fun y => by obtain ⟨x, rfl⟩ := he y; exact h x⟩,
    fun ⟨hi, h⟩ => ⟨hi, fun x => h (e.toOrderHom x)⟩⟩

private lemma omittedSet_faceComposite {k m : ℕ} (is : List ℕ) (h : k + is.length = m)
    (hsort : is.Pairwise (· > ·)) (hle : ∀ i ∈ is, i ≤ m) :
    ∀ i : ℕ, i ∈ omittedSet (faceComposite is h) ↔ i ∈ is := by
  induction is generalizing m with
  | nil =>
    intro i; simp only [List.not_mem_nil, iff_false]; rintro ⟨hi, hne⟩
    obtain rfl : k = m := by simpa using h
    exact hne ⟨i, Nat.lt_succ_of_le hi⟩ (by simp [faceComposite])
  | cons i₀ rest ih =>
    cases m with
    | zero => simp only [List.length_cons] at h; omega
    | succ m =>
      have hsc := List.pairwise_cons.mp hsort; have hi₀ : i₀ ≤ m + 1 := hle i₀ (by simp)
      have h_rest : k + rest.length = m := by simp only [List.length_cons] at h; omega
      have ih' := ih h_rest hsc.2 (fun a ha => by have := hsc.1 a ha; omega)
      have hfin : (Fin.ofNat (m + 2) i₀ : ℕ) = i₀ := Nat.mod_eq_of_lt (by omega)
      have hcomp : ∀ x : Fin (k + 1), ((faceComposite (i₀ :: rest) h).toOrderHom x : ℕ) =
          if ((faceComposite rest h_rest).toOrderHom x : ℕ) < i₀
          then ((faceComposite rest h_rest).toOrderHom x : ℕ)
          else ((faceComposite rest h_rest).toOrderHom x : ℕ) + 1 := fun x => by
        change ((SimplexCategory.δ (Fin.ofNat (m + 2) i₀)).toOrderHom
          ((faceComposite rest h_rest).toOrderHom x) : ℕ) = _; rw [faceMap_val_eq, hfin]
      intro a; simp only [omittedSet, Set.mem_ofPred_eq, List.mem_cons]; constructor
      · rintro ⟨ha_le, hne⟩; rcases lt_trichotomy a i₀ with ha_lt | rfl | ha_gt
        · right; rw [← ih']; refine ⟨by omega, fun x hx => ?_⟩
          have := hne x; rw [hcomp] at this
          simp only [hx, ha_lt, ↓reduceIte] at this; exact this rfl
        · exact Or.inl rfl
        · exfalso; have hpre : a - 1 ∈ omittedSet (faceComposite rest h_rest) := ⟨by omega,
            fun x hx => by have := hne x; rw [hcomp] at this; split_ifs at this <;> omega⟩
          rw [ih'] at hpre; have := hsc.1 (a - 1) hpre; omega
      · rintro (rfl | ha_mem)
        · exact ⟨hi₀, fun x => by rw [hcomp]; split_ifs <;> omega⟩
        · have ha_om := (ih' a).mpr ha_mem; have ha_lt := hsc.1 a ha_mem
          refine ⟨by omega, fun x => ?_⟩; rw [hcomp]; split_ifs <;> [exact ha_om.2 x; omega]

private lemma eq_of_mono_same_omitted {k₁ k₂ m : ℕ}
    (d₁ : ⦋k₁⦌ ⟶ ⦋m⦌) (d₂ : ⦋k₂⦌ ⟶ ⦋m⦌) [hd₁ : Mono d₁] [hd₂ : Mono d₂]
    (h_om : omittedSet d₁ = omittedSet d₂) :
    ∃ hk : k₁ = k₂, d₁ = eqToHom (congrArg SimplexCategory.mk hk) ≫ d₂ := by
  have hd₁_inj := SimplexCategory.mono_iff_injective.mp hd₁
  have hd₂_inj := SimplexCategory.mono_iff_injective.mp hd₂
  let s₁ := Finset.univ.image d₁.toOrderHom; let s₂ := Finset.univ.image d₂.toOrderHom
  have hs_eq : s₁ = s₂ := by
    ext y; simp only [s₁, s₂, Finset.mem_image, Finset.mem_univ, true_and]
    have hmem : ∀ {k} (d : ⦋k⦌ ⟶ ⦋m⦌), (∃ x, d.toOrderHom x = y) ↔ (y : ℕ) ∉ omittedSet d :=
      fun d => by simp only [omittedSet, Set.mem_ofPred_eq, not_and, not_forall, not_not,
        Fin.ext_iff]; exact ⟨fun ⟨x, hx⟩ _ => ⟨x, hx⟩, fun h => h (Nat.le_of_lt_succ y.isLt)⟩
    rw [hmem d₁, hmem d₂, h_om]
  have c1 : s₁.card = k₁ + 1 := by rw [Finset.card_image_of_injective _ hd₁_inj, Finset.card_fin]
  have c2 : s₂.card = k₂ + 1 := by rw [Finset.card_image_of_injective _ hd₂_inj, Finset.card_fin]
  have hk : k₁ = k₂ := by have := c1.symm.trans ((congrArg Finset.card hs_eq).trans c2); omega
  refine ⟨hk, ?_⟩; subst hk
  let e₁ : Fin (k₁ + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono d₁.toOrderHom
    (d₁.toOrderHom.monotone.strictMono_of_injective hd₁_inj)
  let e₂ : Fin (k₁ + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono d₂.toOrderHom
    (d₂.toOrderHom.monotone.strictMono_of_injective hd₂_inj)
  have eq₁ := Finset.orderEmbOfFin_unique' c1 (f := e₁) fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have eq₂ := Finset.orderEmbOfFin_unique' c1 (f := e₂) fun i => by
    change e₂ i ∈ s₁; rw [hs_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  ext x; exact congrArg Fin.val
    (congrArg (fun (g : Fin (k₁ + 1) ↪o Fin (m + 1)) => g x) (eq₁.trans eq₂.symm))

private lemma list_head_add_length_lt {n j₀ : ℕ} {rest : List ℕ}
    (hsort : (j₀ :: rest).Pairwise (· < ·)) (hbound : ∀ j ∈ j₀ :: rest, j < n) :
    j₀ + rest.length < n := by
  induction rest generalizing j₀ with
  | nil => simpa using hbound j₀ (by simp)
  | cons j₁ rest' ih =>
    have hsc := List.pairwise_cons.mp hsort; have hj₀₁ := hsc.1 j₁ (by simp)
    have h1 := ih hsc.2 (fun j hj => hbound j (by simp [hj])); simp only [List.length_cons]; omega

private lemma degeneracyComposite_id_prefix {n k : ℕ} (js : List ℕ) (h : k + js.length = n)
    (hsort : js.Pairwise (· < ·)) (hbound : ∀ j ∈ js, j < n)
    (b : ℕ) (hb : ∀ j ∈ js, b ≤ j) {x : ℕ} (hx : x ≤ b) (hxn : x < n + 1) :
    ((degeneracyComposite js h).toOrderHom (finAt n x hxn) : ℕ) = x := by
  induction js generalizing k with
  | nil => unfold degeneracyComposite; simp [finAt]
  | cons j₀ rest ih =>
    have hsc := List.pairwise_cons.mp hsort; have hlt := list_head_add_length_lt hsort hbound
    have h_rest : (k + 1) + rest.length = n := by simp only [List.length_cons] at h; omega
    have ih_val := ih h_rest hsc.2 (fun j hj => hbound j (by simp [hj]))
      (fun j hj => hb j (by simp [hj])); have hj₀_bound : b ≤ j₀ := hb j₀ (by simp)
    have hfin : (Fin.ofNat (k + 1) j₀ : ℕ) = j₀ :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons] at h; omega)
    change ((SimplexCategory.σ (Fin.ofNat (k + 1) j₀)).toOrderHom
      ((degeneracyComposite rest h_rest).toOrderHom (finAt n x hxn)) : ℕ) = x
    rw [degeneracyMap_val_eq, hfin, ih_val]; split_ifs <;> omega

private lemma repeatedSet_degeneracyComposite {n k : ℕ} (js : List ℕ) (h : k + js.length = n)
    (hsort : js.Pairwise (· < ·)) (hbound : ∀ j ∈ js, j < n) :
    ∀ j : ℕ, j ∈ repeatedSet (degeneracyComposite js h) ↔ j ∈ js := by
  induction js generalizing k with
  | nil =>
    intro j; simp only [repeatedSet, Set.mem_ofPred_eq, List.not_mem_nil, iff_false, not_exists]
    intro hj heq; have hv := congrArg Fin.val heq; simp [degeneracyComposite, finAt] at hv
  | cons j₀ rest ih =>
    have hsc := List.pairwise_cons.mp hsort; have hlt := list_head_add_length_lt hsort hbound
    have h_rest : (k + 1) + rest.length = n := by simp only [List.length_cons] at h; omega
    have ih' := ih h_rest hsc.2 fun j hj => hbound j (by simp [hj])
    have hfin : (Fin.ofNat (k + 1) j₀ : ℕ) = j₀ :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons] at h; omega)
    have he_prefix : ∀ x ≤ j₀ + 1, ∀ hxn : x < n + 1,
        ((degeneracyComposite rest h_rest).toOrderHom (finAt n x hxn) : ℕ) = x := fun x hx hxn =>
      degeneracyComposite_id_prefix rest h_rest hsc.2 (fun j hj => hbound j (by simp [hj]))
        (j₀ + 1) hsc.1 hx hxn
    have hσ_val : ∀ x : Fin (n + 1), ((degeneracyComposite (j₀ :: rest) h).toOrderHom x : ℕ) =
        if ((degeneracyComposite rest h_rest).toOrderHom x : ℕ) ≤ j₀
        then ((degeneracyComposite rest h_rest).toOrderHom x : ℕ)
        else ((degeneracyComposite rest h_rest).toOrderHom x : ℕ) - 1 := fun x => by
      change ((SimplexCategory.σ (Fin.ofNat (k + 1) j₀)).toOrderHom
        ((degeneracyComposite rest h_rest).toOrderHom x) : ℕ) = _; rw [degeneracyMap_val_eq, hfin]
    intro j; simp only [repeatedSet, Set.mem_ofPred_eq, List.mem_cons]; constructor
    · rintro ⟨hj_le, heq⟩; rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
      · exfalso; have hv := congrArg Fin.val heq
        rw [hσ_val, hσ_val, he_prefix j (by omega), he_prefix (j + 1) (by omega)] at hv
        split_ifs at hv <;> omega
      · exact Or.inl rfl
      · right; rw [← ih']; refine ⟨hj_le, ?_⟩
        have hj₀_n : j₀ < n := hbound j₀ (by simp); have h1 := he_prefix (j₀ + 1) le_rfl (by omega)
        have hm1 := toOrderHom_mono_nat (degeneracyComposite rest h_rest)
          (by omega) (by omega) (by omega : j₀ + 1 ≤ j)
        have hm2 := toOrderHom_mono_nat (degeneracyComposite rest h_rest)
          (by omega) (by omega) (by omega : j ≤ j + 1)
        have hv := congrArg Fin.val heq; rw [hσ_val, hσ_val] at hv; ext; split_ifs at hv <;> omega
    · rintro (hjj | hj_mem)
      · subst hjj; have hj_n : j < n := hbound j (by simp); refine ⟨by omega, ?_⟩; ext
        rw [hσ_val, hσ_val, he_prefix j (by omega), he_prefix (j + 1) le_rfl]; split_ifs <;> omega
      · obtain ⟨hj_le, heq⟩ := (ih' j).mpr hj_mem; refine ⟨hj_le, ?_⟩
        ext; rw [hσ_val, hσ_val, congrArg Fin.val heq]

private lemma epi_val_step {n k : ℕ} (e : ⦋n⦌ ⟶ ⦋k⦌) [he_inst : Epi e] (j : ℕ) (hj : j + 1 ≤ n) :
    (e.toOrderHom (finAt n (j + 1) (by omega)) : ℕ) = (e.toOrderHom (finAt n j (by omega)) : ℕ) +
      if e.toOrderHom (finAt n j (by omega)) = e.toOrderHom (finAt n (j + 1) (by omega))
      then 0 else 1 := by
  have he_surj := SimplexCategory.epi_iff_surjective.mp he_inst
  have hle := toOrderHom_mono_nat e (by omega) (by omega) (by omega : j ≤ j + 1)
  split_ifs with heq
  · rw [heq, add_zero]
  · have hlt : (e.toOrderHom (finAt n j (by omega)) : ℕ) <
        (e.toOrderHom (finAt n (j + 1) (by omega)) : ℕ) :=
      lt_of_le_of_ne hle (Fin.ext_iff.not.mp heq); by_contra hne
    have hk_lt : (e.toOrderHom (finAt n (j + 1) (by omega)) : ℕ) < k + 1 :=
      (e.toOrderHom (finAt n (j + 1) (by omega))).isLt
    let mid : Fin (k + 1) := ⟨(e.toOrderHom (finAt n j (by omega)) : ℕ) + 1, by omega⟩
    obtain ⟨x, hx⟩ := he_surj mid; have hx_lt : (x : ℕ) < n + 1 := x.isLt
    rcases le_or_gt (x : ℕ) j with hxj | hxj
    · have h1 := toOrderHom_mono_nat e hx_lt (by omega : j < n + 1) hxj
      change (e.toOrderHom x : ℕ) ≤ _ at h1; rw [hx] at h1; dsimp [mid] at h1; omega
    · have h2 := toOrderHom_mono_nat e (by omega : j + 1 < n + 1) hx_lt hxj
      change _ ≤ (e.toOrderHom x : ℕ) at h2; rw [hx] at h2; dsimp [mid] at h2; omega

private lemma epi_val_zero {n k : ℕ} (e : ⦋n⦌ ⟶ ⦋k⦌) [he_inst : Epi e] :
    (e.toOrderHom 0 : ℕ) = 0 := by
  obtain ⟨x, hx⟩ := (SimplexCategory.epi_iff_surjective.mp he_inst) 0
  have := e.toOrderHom.monotone (Fin.zero_le x); rw [hx] at this; exact Nat.eq_zero_of_le_zero this

private lemma epi_val_last {n k : ℕ} (e : ⦋n⦌ ⟶ ⦋k⦌) [he_inst : Epi e] :
    (e.toOrderHom (finAt n n (Nat.lt_succ_self n)) : ℕ) = k := by
  obtain ⟨x, hx⟩ := (SimplexCategory.epi_iff_surjective.mp he_inst) (Fin.last k)
  have hx_lt : (x : ℕ) < n + 1 := x.isLt
  have h1 := toOrderHom_mono_nat e hx_lt (Nat.lt_succ_self n) (Nat.le_of_lt_succ hx_lt)
  change (e.toOrderHom x : ℕ) ≤ _ at h1; rw [hx, Fin.val_last] at h1
  have h2 : (e.toOrderHom (finAt n n (Nat.lt_succ_self n)) : ℕ) < k + 1 := by
    simpa [SimplexCategory.len_mk] using (e.toOrderHom (finAt n n (Nat.lt_succ_self n))).isLt
  omega

private lemma eq_of_epi_same_repeated {n k₁ k₂ : ℕ}
    (e₁ : ⦋n⦌ ⟶ ⦋k₁⦌) (e₂ : ⦋n⦌ ⟶ ⦋k₂⦌) [Epi e₁] [Epi e₂]
    (h_rep : repeatedSet e₁ = repeatedSet e₂) :
    ∃ hk : k₁ = k₂, e₁ = e₂ ≫ eqToHom (congrArg SimplexCategory.mk hk.symm) := by
  have hval : ∀ i : ℕ, ∀ hi : i < n + 1,
      (e₁.toOrderHom (finAt n i hi) : ℕ) = (e₂.toOrderHom (finAt n i hi) : ℕ) := by
    intro i hi; induction i with
    | zero => exact (epi_val_zero e₁).trans (epi_val_zero e₂).symm
    | succ j ih =>
      have hj : j + 1 ≤ n := Nat.lt_succ_iff.mp hi
      rw [epi_val_step e₁ j hj, epi_val_step e₂ j hj, ih (by omega)]
      have hm : ∀ {k} (e : ⦋n⦌ ⟶ ⦋k⦌), j ∈ repeatedSet e ↔
          e.toOrderHom (finAt n j (by omega)) = e.toOrderHom (finAt n (j + 1) hi) :=
        fun e => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
      simp [(hm e₁).symm.trans ((congrArg (j ∈ ·) h_rep).to_iff.trans (hm e₂))]
  have hk : k₁ = k₂ := by
    have := hval n (Nat.lt_succ_self n); rwa [epi_val_last e₁, epi_val_last e₂] at this
  refine ⟨hk, ?_⟩; subst hk; ext x; exact hval x.1 x.2

private lemma epi_factor_exists {n k : ℕ} (e : ⦋n⦌ ⟶ ⦋k⦌) [Epi e] :
    ∃ (js : List ℕ), js.Pairwise (· < ·) ∧ (∀ j ∈ js, j < n) ∧
      ∃ (hdim : k + js.length = n), e = degeneracyComposite js hdim := by
  let p : ℕ → Bool := fun j => if hj : j < n then
    decide (e.toOrderHom (finAt n j (by omega)) = e.toOrderHom (finAt n (j + 1) (by omega)))
    else false
  let js := (List.range n).filter p
  have hjs_sort : js.Pairwise (· < ·) := (List.pairwise_lt_range (n := n)).filter p
  have hjs_mem : ∀ j, j ∈ js ↔ j ∈ repeatedSet e := fun j => by
    simp only [js, List.mem_filter, List.mem_range, p, repeatedSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hj, hp⟩ => ⟨hj, by simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hp; exact hp⟩,
      fun ⟨hj, heq⟩ => ⟨Nat.lt_of_succ_le hj, by simp [Nat.lt_of_succ_le hj, heq]⟩⟩
  have hjs_lt : ∀ j ∈ js, j < n := fun j hj => ((hjs_mem j).mp hj).1
  have hstep_count : ∀ (m : ℕ) (hm : m ≤ n),
      (e.toOrderHom (finAt n m (by omega)) : ℕ) + ((List.range m).filter p).length = m := by
    intro m hm; induction m with
    | zero => simp [finAt, epi_val_zero e]
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, epi_val_step e m hm]
      have ihm := ih (by omega); have hpm : p m = true ↔ e.toOrderHom (finAt n m (by omega)) =
          e.toOrderHom (finAt n (m + 1) (by omega)) := by simp [p, show m < n by omega]
      split_ifs with heq
      · simp [hpm.mpr heq]; omega
      · have hpf : p m = false := Bool.eq_false_iff.mpr fun h => heq (hpm.mp h); simp [hpf]; omega
  have hdim : k + js.length = n := by have h := hstep_count n le_rfl; rwa [epi_val_last e] at h
  have := degeneracyComposite_epi js hdim
  obtain ⟨hk, heq⟩ := eq_of_epi_same_repeated e (degeneracyComposite js hdim)
    (by ext j; rw [repeatedSet_degeneracyComposite js hdim hjs_sort hjs_lt, hjs_mem])
  exact ⟨js, hjs_sort, hjs_lt, hdim, by simpa using heq⟩

private lemma mono_factor_exists {k m : ℕ} (d : ⦋k⦌ ⟶ ⦋m⦌) [hd_inst : Mono d] :
    ∃ (is : List ℕ), is.Pairwise (· > ·) ∧ (∀ i ∈ is, i ≤ m) ∧
      ∃ (hdim : k + is.length = m), d = faceComposite is hdim := by
  let p : ℕ → Bool := fun i => decide (∀ x : Fin (k + 1), (d.toOrderHom x : ℕ) ≠ i)
  let is := ((List.range (m + 1)).filter p).reverse
  have his_sort : is.Pairwise (· > ·) := List.pairwise_reverse.mpr
    (by simpa [gt_iff_lt] using (List.pairwise_lt_range (n := m + 1)).filter p)
  have his_mem : ∀ i, i ∈ is ↔ i ∈ omittedSet d := fun i => by
    simp only [is, List.mem_reverse, List.mem_filter, List.mem_range, p, decide_eq_true_eq,
      omittedSet, Set.mem_ofPred_eq, Nat.lt_succ_iff]
  have his_le : ∀ i ∈ is, i ≤ m := fun i hi => ((his_mem i).mp hi).1
  have hdim : k + is.length = m := by
    have hd_inj := SimplexCategory.mono_iff_injective.mp hd_inst
    have hsplit : ∀ l : List ℕ, (l.filter p).length + (l.filter (!p ·)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => by_cases h : p a = true <;> simp [h] <;> omega
    have htot := hsplit (List.range (m + 1)); rw [List.length_range] at htot
    have hnot : ((List.range (m + 1)).filter (!p ·)).length = k + 1 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have hset : ((List.range (m + 1)).filter (!p ·)).toFinset =
          Finset.univ.image (fun x : Fin (k + 1) => (d.toOrderHom x : ℕ)) := by
        ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, p,
          Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_not, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨hx ▸ (d.toOrderHom x).isLt, x, hx⟩⟩
      rw [hset, Finset.card_image_of_injective _ (fun a b h => hd_inj (Fin.ext h)), Finset.card_fin]
    have his_len : is.length = ((List.range (m + 1)).filter p).length := by simp [is]
    omega
  have := faceComposite_mono is hdim
  obtain ⟨hk, heq⟩ := eq_of_mono_same_omitted d (faceComposite is hdim)
    (by ext i; rw [omittedSet_faceComposite is hdim his_sort his_le, his_mem])
  exact ⟨is, his_sort, his_le, hdim, by simpa using heq⟩

/-- Canonical epi-mono factorisation in `SimplexCategory` (`prop:factorisation-simplex`, Richter
10.1.4): every `f : ⦋n⦌ ⟶ ⦋m⦌` factors uniquely as increasing degeneracies `js` (`< n`) followed
by decreasing faces `is` (`≤ m`) with `m = n - js.length + is.length`. -/
theorem simplex_factorisation_exists_unique {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    ∃! p : List ℕ × List ℕ,
      p.1.Pairwise (· < ·) ∧ (∀ j ∈ p.1, j < n) ∧
      p.2.Pairwise (· > ·) ∧ (∀ i ∈ p.2, i ≤ m) ∧
      ∃ (h₁ : (n - p.1.length) + p.1.length = n) (h₂ : (n - p.1.length) + p.2.length = m),
        f = degeneracyComposite p.1 h₁ ≫ faceComposite p.2 h₂ := by
  let e₀ : ⦋n⦌ ⟶ ⦋(Limits.image f).len⦌ :=
    Limits.factorThruImage f ≫ eqToHom (SimplexCategory.mk_len _).symm
  let d₀ : ⦋(Limits.image f).len⦌ ⟶ ⦋m⦌ := eqToHom (SimplexCategory.mk_len _) ≫ Limits.image.ι f
  have he₀ : Epi e₀ := epi_comp _ _; have hd₀ : Mono d₀ := mono_comp _ _
  have hfac₀ : e₀ ≫ d₀ = f := by simp [e₀, d₀, Limits.image.fac]
  obtain ⟨js, hjs_sort, hjs_lt, hdim₁, he₀_eq⟩ := epi_factor_exists e₀
  obtain ⟨is, his_sort, his_le, hdim₂, hd₀_eq⟩ := mono_factor_exists d₀
  have hlen_sub : (Limits.image f).len = n - js.length := by omega
  have h₁ : (n - js.length) + js.length = n := by omega
  have h₂ : (n - js.length) + is.length = m := by omega
  have hcomp_eq : ∀ k (hk : k = n - js.length) (hd1 : k + js.length = n)
      (hd2 : k + is.length = m), degeneracyComposite js hd1 ≫ faceComposite is hd2 =
      degeneracyComposite js h₁ ≫ faceComposite is h₂ := by rintro _ rfl _ _; rfl
  have hfac_eq : degeneracyComposite js h₁ ≫ faceComposite is h₂ = f := by
    rw [← hcomp_eq _ hlen_sub hdim₁ hdim₂, ← he₀_eq, ← hd₀_eq, hfac₀]
  refine ⟨⟨js, is⟩, ⟨hjs_sort, hjs_lt, his_sort, his_le, h₁, h₂, hfac_eq.symm⟩, ?_⟩
  rintro ⟨js', is'⟩ ⟨hjs'_sort, hjs'_lt, his'_sort, his'_le, h₁', h₂', hfac'⟩
  have he' := degeneracyComposite_epi js' h₁'; have hd' := faceComposite_mono is' h₂'
  have he := degeneracyComposite_epi js h₁; have hd := faceComposite_mono is h₂
  have hom_eq : omittedSet (faceComposite is' h₂') = omittedSet (faceComposite is h₂) := by
    rw [← omittedSet_comp_of_epi (degeneracyComposite js' h₁') (faceComposite is' h₂'),
      ← hfac', ← hfac_eq,
      ← omittedSet_comp_of_epi (degeneracyComposite js h₁) (faceComposite is h₂)]
  have his_eq : is' = is := his'_sort.eq_of_mem_iff his_sort fun i => by
    rw [← omittedSet_faceComposite is' h₂' his'_sort his'_le i,
      ← omittedSet_faceComposite is h₂ his_sort his_le i, hom_eq]
  subst his_eq
  have h_fac_eq : degeneracyComposite js' h₁' ≫ faceComposite is' h₂' =
      degeneracyComposite js h₁ ≫ faceComposite is' h₂ := hfac'.symm.trans hfac_eq.symm
  obtain ⟨hk, hd_eq'⟩ :=
    eq_of_mono_same_omitted (faceComposite is' h₂') (faceComposite is' h₂) hom_eq
  have he_eq : degeneracyComposite js' h₁' ≫ eqToHom (congrArg SimplexCategory.mk hk) =
      degeneracyComposite js h₁ := by
    rw [← cancel_mono (faceComposite is' h₂), Category.assoc, ← hd_eq', h_fac_eq]
  have hrep_eq : repeatedSet (degeneracyComposite js' h₁') =
      repeatedSet (degeneracyComposite js h₁) := by
    rw [← he_eq]; ext j
    simp only [repeatedSet, Set.mem_ofPred_eq, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, SimplexCategory.eqToHom_toOrderHom]
    exact ⟨fun ⟨hj, h⟩ => ⟨hj, by rw [h]⟩, fun ⟨hj, h⟩ => ⟨hj, (Fin.castOrderIso _).injective h⟩⟩
  have hjs_eq : js' = js := hjs'_sort.eq_of_mem_iff hjs_sort fun j => by
    rw [← repeatedSet_degeneracyComposite js' h₁' hjs'_sort hjs'_lt j,
      ← repeatedSet_degeneracyComposite js h₁ hjs_sort hjs_lt j, hrep_eq]
  exact Prod.ext hjs_eq rfl

end SimplexCategoryAndFactorisation

section SimplicialObjectsAndRelations

/-! ## Simplicial & Cosimplicial Objects (`Def:SimplicialObject`, `Rem:SimpCoSimpRelations`) -/

/-- A simplicial object in `C` is a functor `SimplexCategoryᵒᵖ ⥤ C` (`Def:SimplicialObject`). -/
abbrev SimplicialObj (C : Type u) [Category.{v} C] := SimplicialObject C

/-- A cosimplicial object in `C` is a functor `SimplexCategory ⥤ C` (`Def:SimplicialObject`). -/
abbrev CosimplicialObj (C : Type u) [Category.{v} C] := CosimplicialObject C

section SimplicialIdentities
variable {C : Type u} [Category.{v} C] (S : SimplicialObject C)

/-- First simplicial identity (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_δ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 3)} (H : i.castSucc < j) :
    S.δ j ≫ S.δ i = S.δ i.castSucc ≫ S.δ (j.pred H.ne_zero) := S.δ_comp_δ' H

/-- Second simplicial identity (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    S.σ j ≫ S.σ i.castSucc = S.σ i ≫ S.σ j.succ := S.σ_comp_σ H

/-- Third simplicial identity, case `i < j` (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_σ_lt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    S.σ j.succ ≫ S.δ i.castSucc = S.δ i ≫ S.σ j := S.δ_comp_σ_of_le H

/-- Third simplicial identity, case `i = j` (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_σ_self {n : ℕ} (j : Fin (n + 1)) : S.σ j ≫ S.δ j.castSucc = 𝟙 _ :=
  S.δ_comp_σ_self

/-- Third simplicial identity, case `i = j + 1` (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_σ_succ {n : ℕ} (j : Fin (n + 1)) : S.σ j ≫ S.δ j.succ = 𝟙 _ :=
  S.δ_comp_σ_succ

/-- Third simplicial identity, case `i > j + 1` (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_σ_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    S.σ j.castSucc ≫ S.δ i.succ = S.δ i ≫ S.σ j := S.δ_comp_σ_of_gt H

/-- Combined three-case simplicial identity for `S.σ j ≫ S.δ i` (`Rem:SimpCoSimpRelations`). -/
theorem simplicial_δ_comp_σ_cases {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (∀ h : (i : ℕ) < (j : ℕ), S.σ j ≫ S.δ i = S.δ ⟨i, by omega⟩ ≫ S.σ ⟨j - 1, by omega⟩) ∧
      ((i : ℕ) = (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1 → S.σ j ≫ S.δ i = 𝟙 _) ∧
      (∀ h : (j : ℕ) + 1 < (i : ℕ),
        S.σ j ≫ S.δ i = S.δ ⟨i - 1, by omega⟩ ≫ S.σ ⟨j, by omega⟩) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => S.δ_comp_σ_of_gt' (Fin.lt_def.mpr h)⟩
  · let i' : Fin (n + 2) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
    have hi : i'.castSucc = i := Fin.ext rfl
    have hj : j'.succ = j := Fin.ext (by dsimp [j']; omega)
    have heq := S.δ_comp_σ_of_le (i := i') (j := j')
      (Fin.le_def.mpr (by dsimp [i', j']; omega))
    rw [hi, hj] at heq; exact heq
  · rcases h with h | h <;> [exact S.δ_comp_σ_self' (Fin.ext h); exact S.δ_comp_σ_succ' (Fin.ext h)]

end SimplicialIdentities

section CosimplicialIdentities
variable {C : Type u} [Category.{v} C] (K : CosimplicialObject C)

/-- First cosimplicial identity (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_δ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 3)} (H : i.castSucc < j) :
    K.δ i ≫ K.δ j = K.δ (j.pred H.ne_zero) ≫ K.δ i.castSucc := K.δ_comp_δ' H

/-- Second cosimplicial identity (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    K.σ i.castSucc ≫ K.σ j = K.σ j.succ ≫ K.σ i := K.σ_comp_σ H

/-- Third cosimplicial identity, case `i < j` (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_σ_lt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    K.δ i.castSucc ≫ K.σ j.succ = K.σ j ≫ K.δ i := K.δ_comp_σ_of_le H

/-- Third cosimplicial identity, case `i = j` (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_σ_self {n : ℕ} (j : Fin (n + 1)) : K.δ j.castSucc ≫ K.σ j = 𝟙 _ :=
  K.δ_comp_σ_self

/-- Third cosimplicial identity, case `i = j + 1` (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_σ_succ {n : ℕ} (j : Fin (n + 1)) : K.δ j.succ ≫ K.σ j = 𝟙 _ :=
  K.δ_comp_σ_succ

/-- Third cosimplicial identity, case `i > j + 1` (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_σ_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    K.δ i.succ ≫ K.σ j.castSucc = K.σ j ≫ K.δ i := K.δ_comp_σ_of_gt H

/-- Combined three-case cosimplicial identity for `K.δ i ≫ K.σ j` (`Rem:SimpCoSimpRelations`). -/
theorem cosimplicial_δ_comp_σ_cases {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (∀ h : (i : ℕ) < (j : ℕ), K.δ i ≫ K.σ j = K.σ ⟨j - 1, by omega⟩ ≫ K.δ ⟨i, by omega⟩) ∧
      ((i : ℕ) = (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1 → K.δ i ≫ K.σ j = 𝟙 _) ∧
      (∀ h : (j : ℕ) + 1 < (i : ℕ),
        K.δ i ≫ K.σ j = K.σ ⟨j, by omega⟩ ≫ K.δ ⟨i - 1, by omega⟩) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => K.δ_comp_σ_of_gt' (Fin.lt_def.mpr h)⟩
  · let i' : Fin (n + 2) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
    have hi : i'.castSucc = i := Fin.ext rfl
    have hj : j'.succ = j := Fin.ext (by dsimp [j']; omega)
    have heq := K.δ_comp_σ_of_le (i := i') (j := j')
      (Fin.le_def.mpr (by dsimp [i', j']; omega))
    rw [hi, hj] at heq; exact heq
  · rcases h with h | h <;> [exact K.δ_comp_σ_self' (Fin.ext h); exact K.δ_comp_σ_succ' (Fin.ext h)]

end CosimplicialIdentities

end SimplicialObjectsAndRelations

section TopologicalSimplicesAndFunctorG

/-! ## Section 2.5: Topological Simplices, Functor `G`, and Geometric Realization -/

/-- Set-theoretic subtype description of the topological `n`-simplex (`Def:TopSimplex`). -/
abbrev TopSimplexSubtype (n : ℕ) : Type :=
  { x : Fin (n + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

/-- Homeomorphism `StdSimplex ℝ (Fin (n + 1)) ≃ₜ TopSimplexSubtype n` (`Def:TopSimplex`). -/
noncomputable def topSimplexHomeoSubtype (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ TopSimplexSubtype n where
  toFun x := ⟨x.weights, x.weights_nonneg, x.total_of_fintype⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm x.1, fun i => by simpa using x.2.1 i,
    by simpa [Finsupp.sum_fintype] using x.2.2⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := Continuous.subtype_mk
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous _
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
    exact continuous_subtype_val

/-- The `i`-th topological face map `f^{n+1}_i : Δ^n → Δ^{n+1}` (`Def:TopSimplex`). -/
noncomputable def topFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map (SimplexCategory.δ i).toOrderHom,
    StdSimplex.continuous_map ℝ (SimplexCategory.δ i).toOrderHom⟩

/-- `topFaceMap i` places `0` at the `i`-th coordinate (`Def:TopSimplex`). -/
theorem topFaceMap_weights_self {n : ℕ} (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 1))) :
    (topFaceMap i x).weights i = 0 := by
  change (StdSimplex.map (SimplexCategory.δ i).toOrderHom x).weights i = 0
  rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
  intro ⟨k, hk⟩; exact Fin.succAbove_ne i k hk

/-- `topFaceMap i` keeps weight `x_k` at position `Fin.succAbove i k` (`Def:TopSimplex`). -/
theorem topFaceMap_weights_succAbove {n : ℕ} (i : Fin (n + 2))
    (x : StdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    (topFaceMap i x).weights (Fin.succAbove i k) = x.weights k := by
  change (StdSimplex.map (Fin.succAbove i) x).weights (Fin.succAbove i k) = x.weights k
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective x.weights k

/-- Explicit coordinate formula for `topFaceMap i` (`Def:TopSimplex`). -/
theorem topFaceMap_weights_eq {n : ℕ} (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 2)) : (topFaceMap i x).weights k =
      if hlt : (k : ℕ) < (i : ℕ) then x.weights ⟨k, by omega⟩
      else if (k : ℕ) = (i : ℕ) then 0 else x.weights ⟨(k : ℕ) - 1, by omega⟩ := by
  split_ifs with hlt heq
  · let k₀ : Fin (n + 1) := ⟨k, by omega⟩
    have hs : Fin.succAbove i k₀ = k := by
      rw [Fin.succAbove_of_castSucc_lt i k₀ (Fin.lt_def.mpr hlt)]; ext; rfl
    conv_lhs => rw [← hs]; exact topFaceMap_weights_succAbove i x k₀
  · rw [Fin.ext heq]; exact topFaceMap_weights_self i x
  · let k₀ : Fin (n + 1) := ⟨(k : ℕ) - 1, by omega⟩
    have hs : Fin.succAbove i k₀ = k := by
      rw [Fin.succAbove_of_le_castSucc i k₀ (Fin.le_def.mpr (by dsimp [k₀]; omega))]
      ext; dsimp [k₀]; omega
    conv_lhs => rw [← hs]; exact topFaceMap_weights_succAbove i x k₀

/-- The `j`-th topological degeneracy map `s^n_j : Δ^{n+1} → Δ^n` (`Def:TopSimplex`). -/
noncomputable def topDegeneracyMap {n : ℕ} (j : Fin (n + 1)) :
    C(StdSimplex ℝ (Fin (n + 2)), StdSimplex ℝ (Fin (n + 1))) :=
  ⟨StdSimplex.map (SimplexCategory.σ j).toOrderHom,
    StdSimplex.continuous_map ℝ (SimplexCategory.σ j).toOrderHom⟩

private lemma predAbove_eq_iff_lt {n : ℕ} {j k : Fin (n + 1)} (hlt : (k : ℕ) < (j : ℕ))
    (a : Fin (n + 2)) : j.predAbove a = k ↔ a = k.castSucc := by
  refine ⟨fun hp => ?_, fun h => ?_⟩
  · by_cases ha : a ≤ j.castSucc
    · rw [Fin.predAbove_of_le_castSucc j a ha] at hp; ext; simpa using congrArg Fin.val hp
    · rw [Fin.predAbove_of_castSucc_lt j a (lt_of_not_ge ha)] at hp
      have ha' : (j : ℕ) < (a : ℕ) := lt_of_not_ge ha
      have : (a : ℕ) - 1 = (k : ℕ) := congrArg Fin.val hp; omega
  · subst h; rw [Fin.predAbove_of_le_castSucc j k.castSucc (Fin.le_def.mpr (by dsimp; omega))]; rfl

private lemma predAbove_eq_iff_self {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2)) :
    j.predAbove a = j ↔ a = j.castSucc ∨ a = j.succ := by
  refine ⟨fun hp => ?_, by rintro (rfl | rfl) <;> simp⟩
  by_cases ha : a ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc j a ha] at hp; left; ext; simpa using congrArg Fin.val hp
  · rw [Fin.predAbove_of_castSucc_lt j a (lt_of_not_ge ha)] at hp
    have ha' : (j : ℕ) < (a : ℕ) := lt_of_not_ge ha
    have : (a : ℕ) - 1 = (j : ℕ) := congrArg Fin.val hp; right; ext; simp; omega

private lemma predAbove_eq_iff_gt {n : ℕ} {j k : Fin (n + 1)} (hgt : (j : ℕ) < (k : ℕ))
    (a : Fin (n + 2)) : j.predAbove a = k ↔ a = k.succ := by
  refine ⟨fun hp => ?_, by rintro rfl; rw [Fin.predAbove_of_castSucc_lt j k.succ
    (Fin.lt_def.mpr (by dsimp; omega)), Fin.pred_succ]⟩
  by_cases ha : a ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc j a ha] at hp
    have : (a : ℕ) = (k : ℕ) := congrArg Fin.val hp; have ha' : (a : ℕ) ≤ (j : ℕ) := ha; omega
  · rw [Fin.predAbove_of_castSucc_lt j a (lt_of_not_ge ha)] at hp
    have : (a : ℕ) - 1 = (k : ℕ) := congrArg Fin.val hp
    have ha' : (j : ℕ) < (a : ℕ) := lt_of_not_ge ha; ext; simp; omega

/-- Explicit coordinate formula for `topDegeneracyMap j` (`Def:TopSimplex`). -/
theorem topDegeneracyMap_weights_eq {n : ℕ} (j : Fin (n + 1))
    (x : StdSimplex ℝ (Fin (n + 2))) (k : Fin (n + 1)) : (topDegeneracyMap j x).weights k =
      if (k : ℕ) < (j : ℕ) then x.weights k.castSucc
      else if (k : ℕ) = (j : ℕ) then x.weights j.castSucc + x.weights j.succ
      else x.weights k.succ := by
  change (StdSimplex.map j.predAbove x).weights k = _
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [Finsupp.single_apply]; split_ifs with hlt heq
  · simp_rw [predAbove_eq_iff_lt hlt]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · obtain rfl : k = j := Fin.ext heq; simp_rw [predAbove_eq_iff_self]
    have hdisj : ∀ a : Fin (n + 2), (if a = k.castSucc ∨ a = k.succ then x.weights a else 0) =
        (if a = k.castSucc then x.weights a else 0) + (if a = k.succ then x.weights a else 0) :=
      fun a => by by_cases h1 : a = k.castSucc <;> by_cases h2 : a = k.succ <;>
        simp [h1, h2, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne.symm]
    simp_rw [hdisj, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hgt : (j : ℕ) < (k : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    simp_rw [predAbove_eq_iff_gt hgt]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Functor `G : Δ ⥤ Top` (`Def:G`) is Mathlib's `SimplexCategory.toTop₀`. -/
theorem toTop₀_obj_eq (n : ℕ) :
    SimplexCategory.toTop₀.obj ⦋n⦌ = TopCat.of (StdSimplex ℝ (Fin (n + 1))) := rfl

/-- `SimplexCategory.toTop₀` sends `δ^{n+1}_i` to `topFaceMap i` (`Def:G`). -/
theorem toTop₀_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom = topFaceMap i := rfl

/-- `SimplexCategory.toTop₀` sends `σ^n_j` to `topDegeneracyMap j` (`Def:G`). -/
theorem toTop₀_map_σ {n : ℕ} (j : Fin (n + 1)) :
    (SimplexCategory.toTop₀.map (SimplexCategory.σ j)).hom = topDegeneracyMap j := rfl

/-- `SimplexCategory.toTop.{u}` on face maps `δ^{n+1}_i` (`Def:G`). -/
theorem toTop_map_δ_apply {n : ℕ} (i : Fin (n + 2)) (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.δ i) x = ULift.up (topFaceMap i x.down) := rfl

/-- `SimplexCategory.toTop.{u}` on degeneracy maps `σ^n_j` (`Def:G`). -/
theorem toTop_map_σ_apply {n : ℕ} (j : Fin (n + 1)) (x : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.σ j) x = ULift.up (topDegeneracyMap j x.down) :=
  rfl

/-- `SSet.toTop.{u}` is the left Kan extension of `SimplexCategory.toTop` (`Def:TopRe`). -/
theorem geomRealizationIsLeftKanExtension :
    SSet.toTop.{u}.IsLeftKanExtension SSet.toTopSimplex.{u}.inv := inferInstance

/-- Adjunction `| - | ⊣ Sing` between geometric realization and singular nerve (`Def:TopRe`). -/
noncomputable def geomRealizationAdjSing : SSet.toTop.{u} ⊣ TopCat.toSSet.{u} := sSetTopAdj.{u}

/-- `n`-simplices of `TopCat.toSSet.obj X` identify with continuous maps `Δ^n → X` (`Def:TopRe`). -/
noncomputable def singularSimplicesEquiv (X : TopCat.{u}) (n : ℕ) :
    (TopCat.toSSet.obj X).obj (op ⦋n⦌) ≃ C(StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv X (op ⦋n⦌)

end TopologicalSimplicesAndFunctorG

section CoequalizerAndQuotientModel

/-! ## Explicit Quotient and Coequalizer Model (`Lem:GeomCoeq`) -/

/-- Disjoint union `⨆_{n, s ∈ S_n} Δ^n` before quotienting (`Lem:GeomCoeq`). -/
abbrev GeomPre (S : SSet.{u}) : Type u :=
  Σ (p : Σ n : ℕ, S.obj (op ⦋n⦌)), StdSimplex ℝ (Fin (p.1 + 1))

/-- Generating relation `(⟨m, S(f)(s)⟩, x) ~ (⟨n, s⟩, G(f)(x))` (`Lem:GeomCoeq`). -/
inductive GeomRel (S : SSet.{u}) : GeomPre S → GeomPre S → Prop where
  | rel {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : S.obj (op ⦋n⦌)) (x : StdSimplex ℝ (Fin (m + 1))) :
      GeomRel S ⟨⟨m, S.map f.op s⟩, x⟩ ⟨⟨n, s⟩, StdSimplex.map f.toOrderHom x⟩

/-- Equivalence relation `~_G` generated by `GeomRel S` (`Lem:GeomCoeq`). -/
def geomSetoid (S : SSet.{u}) : Setoid (GeomPre S) := Relation.EqvGen.setoid (GeomRel S)

/-- Explicit quotient space `(⨆_{n, s ∈ S_n} Δ^n) / ~_G` (`Lem:GeomCoeq`). -/
abbrev GeomQuotient (S : SSet.{u}) : Type u := Quotient (geomSetoid S)

lemma continuous_geomSigma (S : SSet.{u}) (n : ℕ) (s : S.obj (op ⦋n⦌)) :
    Continuous (fun x : StdSimplex ℝ (Fin (n + 1)) => (⟨⟨n, s⟩, x⟩ : GeomPre S)) :=
  continuous_sigmaMk (σ := fun p : Σ n : ℕ, S.obj (op ⦋n⦌) => StdSimplex ℝ (Fin (p.1 + 1)))
    (i := (⟨n, s⟩ : Σ n : ℕ, S.obj (op ⦋n⦌)))

/-- Canonical inclusion `ι_{n, s}(x) ↦ [ι_{n, s}(x)]` into `GeomQuotient S` (`Lem:GeomCoeq`). -/
def geomMk (S : SSet.{u}) (n : ℕ) (s : S.obj (op ⦋n⦌)) (x : StdSimplex ℝ (Fin (n + 1))) :
    GeomQuotient S := Quotient.mk (geomSetoid S) ⟨⟨n, s⟩, x⟩

theorem continuous_geomMk (S : SSet.{u}) (n : ℕ) (s : S.obj (op ⦋n⦌)) : Continuous (geomMk S n s) :=
  continuous_quotient_mk'.comp (continuous_geomSigma S n s)

theorem geomMk_rel (S : SSet.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : S.obj (op ⦋n⦌))
    (x : StdSimplex ℝ (Fin (m + 1))) :
    geomMk S m (S.map f.op s) x = geomMk S n s (StdSimplex.map f.toOrderHom x) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (GeomRel.rel f s x))

/-- The quotient space `GeomQuotient S` as an object of `TopCat.{u}` (`Lem:GeomCoeq`). -/
noncomputable def geomQuotientObj (S : SSet.{u}) : TopCat.{u} := TopCat.of (GeomQuotient S)

lemma geomQuotient_lift_sound {S : SSet.{u}} {α : Sort*} (f : GeomPre S → α)
    (hf : ∀ {m n} (g : ⦋m⦌ ⟶ ⦋n⦌) (s : S.obj (op ⦋n⦌)) (x : StdSimplex ℝ (Fin (m + 1))),
      f ⟨⟨m, S.map g.op s⟩, x⟩ = f ⟨⟨n, s⟩, StdSimplex.map g.toOrderHom x⟩)
    {a b} (hab : (geomSetoid S).r a b) : f a = f b := by
  induction hab with
  | rel _ _ h => cases h with | rel g s x => exact hf g s x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma geomQuotientMap_respects {S S' : SSet.{u}} (α : S ⟶ S') {a b} (hab : (geomSetoid S).r a b) :
    (geomSetoid S').r (⟨⟨a.1.1, α.app (op ⦋a.1.1⦌) a.1.2⟩, a.2⟩ : GeomPre S')
      ⟨⟨b.1.1, α.app (op ⦋b.1.1⦌) b.1.2⟩, b.2⟩ :=
  Quotient.exact <| geomQuotient_lift_sound
    (fun p => geomMk S' p.1.1 (α.app (op ⦋p.1.1⦌) p.1.2) p.2) (fun g s x => by
      have hnat : α.app (op ⦋_⦌) (S.map g.op s) = S'.map g.op (α.app (op ⦋_⦌) s) :=
        ConcreteCategory.congr_hom (α.naturality g.op) s
      dsimp; rw [hnat]; exact geomMk_rel S' g (α.app (op ⦋_⦌) s) x) hab

/-- Continuous map `GeomQuotient S ⟶ GeomQuotient S'` induced by `α : S ⟶ S'` (`Lem:GeomCoeq`). -/
noncomputable def geomQuotientMap {S S' : SSet.{u}} (α : S ⟶ S') :
    geomQuotientObj S ⟶ geomQuotientObj S' := TopCat.ofHom
  ⟨Quotient.map' (fun a => (⟨⟨a.1.1, α.app (op ⦋a.1.1⦌) a.1.2⟩, a.2⟩ : GeomPre S'))
    (fun {_ _} h => geomQuotientMap_respects α h),
  Continuous.quotient_map' (continuous_sigma_iff.mpr fun q =>
    continuous_geomSigma S' q.1 (α.app (op ⦋q.1⦌) q.2))
    (fun {_ _} h => geomQuotientMap_respects α h)⟩

/-- Action of `geomQuotientMap α` on representatives `[ι_{n, s}(x)]` (`Lem:GeomCoeq`). -/
theorem geomQuotientMap_geomMk {S S' : SSet.{u}} (α : S ⟶ S') (n : ℕ) (s : S.obj (op ⦋n⦌))
    (x : StdSimplex ℝ (Fin (n + 1))) :
    geomQuotientMap α (geomMk S n s x) = geomMk S' n (α.app (op ⦋n⦌) s) x := rfl

/-- Functor `SSet.{u} ⥤ TopCat.{u}` assigning `geomQuotientObj S` (`Lem:GeomCoeq`). -/
noncomputable def geomQuotientFunctor : SSet.{u} ⥤ TopCat.{u} where
  obj := geomQuotientObj; map := geomQuotientMap
  map_id S := by ext q; rcases q with ⟨⟨⟨n, s⟩, x⟩⟩; rfl
  map_comp α β := by ext q; rcases q with ⟨⟨⟨n, s⟩, x⟩⟩; rfl

/-- Index type for the relations coproduct `⨆_{f : [m] → [n], s ∈ S_n} Δ^m` (`Lem:GeomCoeq`). -/
abbrev GeomCoeqIndex (S : SSet.{u}) : Type u := Σ (m n : ℕ), (⦋m⦌ ⟶ ⦋n⦌) × S.obj (op ⦋n⦌)

/-- Domain topological space of the coequalizer diagram (`Lem:GeomCoeq`). -/
abbrev GeomCoeqDom (S : SSet.{u}) : Type u := Σ q : GeomCoeqIndex S, StdSimplex ℝ (Fin (q.1 + 1))

/-- Left parallel morphism `ι_{n, s} ∘ G(f)` in the coequalizer diagram (`Lem:GeomCoeq`). -/
noncomputable def geomCoeqLeft (S : SSet.{u}) :
    TopCat.of (GeomCoeqDom S) ⟶ TopCat.of (GeomPre S) := TopCat.ofHom
  ⟨fun a => (⟨⟨a.1.2.1, a.1.2.2.2⟩, StdSimplex.map a.1.2.2.1.toOrderHom a.2⟩ : GeomPre S),
    continuous_sigma_iff.mpr fun q =>
      (continuous_geomSigma S q.2.1 q.2.2.2).comp (StdSimplex.continuous_map ℝ q.2.2.1.toOrderHom)⟩

/-- Right parallel morphism `ι_{m, S(f)(s)}` in the coequalizer diagram (`Lem:GeomCoeq`). -/
noncomputable def geomCoeqRight (S : SSet.{u}) :
    TopCat.of (GeomCoeqDom S) ⟶ TopCat.of (GeomPre S) := TopCat.ofHom
  ⟨fun a => (⟨⟨a.1.1, S.map a.1.2.2.1.op a.1.2.2.2⟩, a.2⟩ : GeomPre S),
    continuous_sigma_iff.mpr fun q => continuous_geomSigma S q.1 (S.map q.2.2.1.op q.2.2.2)⟩

/-- Cofork exhibiting `geomQuotientObj S` as coequalizer (`Lem:GeomCoeq`). -/
noncomputable def geomCoeqFork (S : SSet.{u}) : Limits.Cofork (geomCoeqLeft S) (geomCoeqRight S) :=
  Limits.Cofork.ofπ
    (TopCat.ofHom (Y := geomQuotientObj S) ⟨Quotient.mk (geomSetoid S), continuous_quotient_mk'⟩)
    (by ext ⟨⟨m, n, f, s⟩, x⟩; exact (geomMk_rel S f s x).symm)

/-- `geomQuotientObj S` is a colimit coequalizer in `TopCat.{u}` (`Lem:GeomCoeq`). -/
noncomputable def geomCoeqIsColimit (S : SSet.{u}) : Limits.IsColimit (geomCoeqFork S) :=
  Limits.Cofork.IsColimit.mk _
    (fun c =>
      let hsound : ∀ a b, (geomSetoid S).r a b → c.π a = c.π b := fun _ _ hab =>
        geomQuotient_lift_sound c.π (fun {m n} f s x =>
          (congrArg (fun g : TopCat.of (GeomCoeqDom S) ⟶ c.pt =>
            g ⟨⟨m, n, f, s⟩, x⟩) c.condition).symm) hab
      (TopCat.Hom.equivContinuousMap (geomQuotientObj S) c.pt).symm
        ⟨Quotient.lift c.π hsound, c.π.hom.continuous.quotient_lift hsound⟩)
    (fun c => by ext ⟨⟨n, s⟩, x⟩; rfl)
    (fun c m hm => by
      apply TopCat.ext
      intro q
      refine Quotient.inductionOn q fun ⟨⟨n, s⟩, x⟩ => ?_
      exact congrArg (fun g : TopCat.of (GeomPre S) ⟶ c.pt => g ⟨⟨n, s⟩, x⟩) hm)

private lemma toSSet_map_equiv {X Y : TopCat.{u}} (g : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj X).obj m) :
    TopCat.toSSetObjEquiv Y m ((TopCat.toSSet.map g).app m x) =
      g.hom.comp (TopCat.toSSetObjEquiv X m x) := rfl

/-- Hom-set equivalence `(geomQuotientObj S ⟶ Y) ≃ (S ⟶ TopCat.toSSet.obj Y)` (`Lem:GeomCoeq`). -/
noncomputable def geomQuotientHomEquiv (S : SSet.{u}) (Y : TopCat.{u}) :
    (geomQuotientFunctor.obj S ⟶ Y) ≃ (S ⟶ TopCat.toSSet.obj Y) where
  toFun g :=
    { app := fun m => ↾fun s => (TopCat.toSSetObjEquiv Y m).symm
        ⟨fun x => g (geomMk S m.unop.len s x), g.hom.continuous.comp (continuous_geomMk S _ s)⟩
      naturality := fun m n f => by
        rcases m with ⟨⟨m⟩⟩; rcases n with ⟨⟨n⟩⟩; ext s
        apply (TopCat.toSSetObjEquiv Y (op ⦋n⦌)).injective; ext x; dsimp [SimplexCategory.len_mk]
        rw [← f.op_unop, TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
        exact congrArg g (geomMk_rel S f.unop s x) }
  invFun φ :=
    let f₀ : GeomPre S → Y := fun a =>
      TopCat.toSSetObjEquiv Y (op ⦋a.1.1⦌) (φ.app (op ⦋a.1.1⦌) a.1.2) a.2
    let hsound : ∀ a b, (geomSetoid S).r a b → f₀ a = f₀ b := fun _ _ hab =>
      geomQuotient_lift_sound f₀ (fun {m n} f s x => by
        have hnat : φ.app (op ⦋m⦌) (S.map f.op s) =
            (TopCat.toSSet.obj Y).map f.op (φ.app (op ⦋n⦌) s) :=
          ConcreteCategory.congr_hom (φ.naturality f.op) s
        dsimp [f₀]; rw [hnat, TopCat.toSSetObjEquiv_naturality_apply]; rfl) hab
    (TopCat.Hom.equivContinuousMap (geomQuotientFunctor.obj S) Y).symm
      ⟨Quotient.lift f₀ hsound, (continuous_sigma_iff.mpr fun ⟨n, s⟩ =>
        (TopCat.toSSetObjEquiv Y (op ⦋n⦌) (φ.app (op ⦋n⦌) s)).continuous).quotient_lift
        hsound⟩
  left_inv g := by
    apply TopCat.ext
    intro q
    refine Quotient.inductionOn q fun ⟨⟨n, s⟩, x⟩ => ?_
    dsimp [TopCat.Hom.equivContinuousMap, geomMk]
    exact ContinuousMap.congr_fun ((TopCat.toSSetObjEquiv Y (op ⦋n⦌)).apply_symm_apply _) x
  right_inv φ := by
    apply NatTrans.ext
    funext m
    rcases m with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply (TopCat.toSSetObjEquiv Y (op ⦋m⦌)).injective
    dsimp [SimplexCategory.len_mk, TopCat.Hom.equivContinuousMap, geomMk]
    rw [Equiv.apply_symm_apply]
    ext x
    rfl

/-- Adjunction `geomQuotientFunctor.{u} ⊣ TopCat.toSSet.{u}` (`Lem:GeomCoeq`). -/
noncomputable def geomQuotientAdj : geomQuotientFunctor.{u} ⊣ TopCat.toSSet.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := geomQuotientHomEquiv
      homEquiv_naturality_left_symm := fun {S' S Y} α φ => by
        apply TopCat.ext; intro q
        refine Quotient.inductionOn q fun ⟨⟨n, s⟩, x⟩ => ?_
        dsimp [geomQuotientHomEquiv, geomQuotientMap, geomMk, TopCat.Hom.equivContinuousMap]
        rfl
      homEquiv_naturality_right := fun {S Y Y'} g h => by
        apply NatTrans.ext; funext m; rcases m with ⟨⟨m⟩⟩
        apply ConcreteCategory.hom_ext; intro s
        apply (TopCat.toSSetObjEquiv Y' (op ⦋m⦌)).injective
        dsimp [geomQuotientHomEquiv, SimplexCategory.len_mk]
        rw [Equiv.apply_symm_apply, toSSet_map_equiv]; ext x; dsimp
        rw [Equiv.apply_symm_apply]; rfl }

/-- Natural isomorphism `SSet.toTop.{u} ≅ geomQuotientFunctor.{u}` (`Lem:GeomCoeq`). -/
noncomputable def toTopNatIsoGeomQuotient : SSet.toTop.{u} ≅ geomQuotientFunctor.{u} :=
  Adjunction.leftAdjointUniq sSetTopAdj.{u} geomQuotientAdj.{u}

/-- For every simplicial set `S`, `|S| ≅ geomQuotientObj S` in `TopCat.{u}` (`Lem:GeomCoeq`). -/
noncomputable def toTopIsoGeomQuotient (S : SSet.{u}) : |S| ≅ geomQuotientObj S :=
  toTopNatIsoGeomQuotient.app S

/-- For every simplicial set `S`, `|S| ≃ₜ GeomQuotient S` (`Lem:GeomCoeq`). -/
noncomputable def toTopHomeoGeomQuotient (S : SSet.{u}) : |S| ≃ₜ GeomQuotient S :=
  TopCat.homeoOfIso (toTopIsoGeomQuotient S)

/-- Action of `toTopIsoGeomQuotient S` on `[ι_{n, s}(x)]` (`Lem:GeomCoeq`). -/
theorem toTopIsoGeomQuotient_hom_apply (S : SSet.{u}) (n : ℕ) (s : S.obj (op ⦋n⦌))
    (x : StdSimplex ℝ (Fin (n + 1))) : (toTopIsoGeomQuotient S).hom
      (SSet.toTop.map (SSet.yonedaEquiv.symm s) (⦋n⦌.toTopHomeo.symm x)) = geomMk S n s x := by
  have hadj := Adjunction.homEquiv_leftAdjointUniq_hom_app sSetTopAdj.{u} geomQuotientAdj.{u} S
  have hunit := congrArg (fun φ : S ⟶ TopCat.toSSet.obj (geomQuotientObj S) =>
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) (φ.app (op ⦋n⦌) s) x) hadj
  have hL : TopCat.toSSetObjEquiv (geomQuotientObj S) (op ⦋n⦌)
      ((sSetTopAdj.homEquiv S (geomQuotientObj S) (toTopIsoGeomQuotient S).hom).app
        (op ⦋n⦌) s) x = (toTopIsoGeomQuotient S).hom
      (SSet.toTop.map (SSet.yonedaEquiv.symm s) (⦋n⦌.toTopHomeo.symm x)) := by
    rw [Adjunction.homEquiv_unit]
    change TopCat.toSSetObjEquiv (geomQuotientObj S) (op ⦋n⦌) ((TopCat.toSSet.map
      (toTopIsoGeomQuotient S).hom).app (op ⦋n⦌) ((sSetTopAdj.unit.app S).app (op ⦋n⦌) s)) x = _
    rw [toSSet_map_equiv]
    dsimp [TopCat.toSSetObjEquiv, SimplexCategory.toTopHomeo, TopCat.homeoOfIso]
    congr 1; exact congrArg (fun g : SimplexCategory.toTop.obj ⦋n⦌ ⟶ |S| => g (ULift.up x))
      (sSetTopAdj_unit_app_app_down S (op ⦋n⦌) s)
  have hR : TopCat.toSSetObjEquiv (geomQuotientObj S) (op ⦋n⦌)
      ((geomQuotientAdj.unit.app S).app (op ⦋n⦌) s) x = geomMk S n s x := by
    have h1 : (geomQuotientAdj.unit.app S).app (op ⦋n⦌) s = (TopCat.toSSetObjEquiv
      (geomQuotientObj S) (op ⦋n⦌)).symm ⟨geomMk S n s, continuous_geomMk S n s⟩ := rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  exact hL.symm.trans (hunit.trans hR)

/-- Naturality of `toTopIsoGeomQuotient` on simplicial maps `α : S ⟶ S'` (`Lem:GeomCoeq`). -/
theorem toTop_map_naturality_geomQuotient {S S' : SSet.{u}} (α : S ⟶ S') :
    SSet.toTop.map α ≫ (toTopIsoGeomQuotient S').hom =
      (toTopIsoGeomQuotient S).hom ≫ geomQuotientMap α := toTopNatIsoGeomQuotient.hom.naturality α

end CoequalizerAndQuotientModel

end Papers.arxiv_2603_03375
