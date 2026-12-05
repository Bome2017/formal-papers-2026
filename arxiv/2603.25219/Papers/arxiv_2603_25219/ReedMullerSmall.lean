module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.BinaryRM

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Small-Weight Classification of Binary Reed–Muller Codes

This module proves the Kasami–Tokura small-weight structure of binary Reed–Muller codes needed for
Nezami–Haah's classification of small unital triorthogonal subspaces (`nezami2022`), completely
under standard Lean axioms:

1. `reedMuller_no_weight_between_d_and_three_halves_d`: no codeword in $\mathcal{R}_2(r, m)$ has
   Hamming weight strictly between $d = 2^{m - r}$ and $\frac{3}{2} d$.
2. `reedMuller_small_weight_le4`: every nonzero codeword in $\mathcal{R}_2(r, m)$ with
   $m - r \le 4$ and $4 w(f) < 7 \cdot 2^{m - r}$ is either an $(m - r)$-flat indicator or the
   symmetric difference of two $(m - r)$-flats intersecting in an $(m - r - 2)$-flat.
-/

public section

noncomputable section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2603_25219

/-! ### 1. Affine-equivalence helpers on affine subspaces -/

private lemma rmIndicator_comp_affineEquiv {m : ℕ}
    (e : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    (fun x ↦ rmIndicator (L : Set (Fin m → ZMod 2)) (e x)) =
      rmIndicator
        ((L.map e.symm.toAffineMap : AffineSubspace (ZMod 2) _) : Set (Fin m → ZMod 2)) := by
  classical
  ext x
  rw [rmIndicator_apply, rmIndicator_apply]
  have hiff : e x ∈ (L : Set (Fin m → ZMod 2)) ↔
      x ∈ (L.map e.symm.toAffineMap : Set (Fin m → ZMod 2)) := by
    simp only [SetLike.mem_coe, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, h⟩ ↦ by
      have : e x = y := by simpa using congrArg e h.symm
      rwa [this]⟩
  by_cases hx : e x ∈ (L : Set (Fin m → ZMod 2))
  · simp [hx]
  · simp [hx]

private lemma finrank_direction_map_affineEquiv {m : ℕ}
    (e : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (L.map e.toAffineMap).direction =
      Module.finrank (ZMod 2) L.direction := by
  rcases L.eq_bot_or_nonempty with rfl | hL
  · rw [AffineSubspace.map_bot, AffineSubspace.direction_bot]
  · rw [AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap, LinearEquiv.finrank_map_eq]

private lemma map_affineEquiv_inf {m : ℕ}
    (e : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    (L₁ ⊓ L₂).map e.toAffineMap = L₁.map e.toAffineMap ⊓ L₂.map e.toAffineMap := by
  ext x
  have hmem_inf : ∀ (A B : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) (z : Fin m → ZMod 2),
      z ∈ A ⊓ B ↔ z ∈ A ∧ z ∈ B := fun _ _ _ ↦ Iff.rfl
  simp only [AffineSubspace.mem_map, hmem_inf, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨y, h1, rfl⟩, ⟨y, h2, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
    have hy : y₁ = y₂ := e.injective (h1.trans h2.symm)
    subst hy; exact ⟨y₁, ⟨hy₁, hy₂⟩, h1⟩

/-! ### 2. First weight gap of binary Reed–Muller codes (Kasami–Tokura) -/

/-- **First weight gap of binary Reed–Muller codes**: no codeword in $\mathcal{R}_2(r, m)$ has
Hamming weight strictly between $2^{m - r}$ and $\frac{3}{2} \cdot 2^{m - r}$. -/
theorem reedMuller_no_weight_between_d_and_three_halves_d :
    ∀ {m r : ℕ}, r ≤ m → ∀ {f : (Fin m → ZMod 2) → ZMod 2},
      f ∈ rmCode (r : ℤ) m →
      2 ^ (m - r) < hammingNorm f →
      3 * 2 ^ (m - r) ≤ 2 * hammingNorm f
  | 0, r, hrm, f, _, hgt => by
    have hr0 : r = 0 := by omega
    subst hr0; have hle := hammingNorm_le_two_pow f; simp at hgt hle; omega
  | m + 1, r, hrm, f, hf, hgt => by
    by_cases hr0 : r = 0
    · subst hr0; have hle := hammingNorm_le_two_pow f; simp only [Nat.sub_zero] at hgt; omega
    · by_cases hr1 : r = 1
      · subst hr1
        have h1 : (1 : (Fin (m + 1) → ZMod 2) → ZMod 2) ∈ rmCode 1 (m + 1) :=
          one_mem_rmCode (by omega) (m + 1)
        by_cases hf1 : f = 1
        · subst hf1
          have hnorm : hammingNorm (1 : (Fin (m + 1) → ZMod 2) → ZMod 2) = 2 ^ (m + 1) := by
            have := hammingNorm_add_compl_one (1 : (Fin (m + 1) → ZMod 2) → ZMod 2)
            have h0 : (1 : (Fin (m + 1) → ZMod 2) → ZMod 2) + 1 = 0 := by
              ext x; exact zmod2_add_self 1
            rw [h0, hammingNorm_zero, add_zero] at this; exact this
          rw [hnorm, show m + 1 - 1 = m by omega, pow_succ']; omega
        · have hne : (1 : (Fin (m + 1) → ZMod 2) → ZMod 2) + f ≠ 0 := fun h ↦ hf1 <| by
            ext x; exact ((zmod2_add_eq_zero_iff 1 (f x)).mp (congrFun h x)).symm
          have hge := le_hammingNorm_of_mem_rmCode (r := 1) (m := m + 1)
            (by omega) (Submodule.add_mem _ h1 hf) hne
          have hsum := hammingNorm_add_compl_one f
          rw [show m + 1 - 1 = m by omega] at hge hgt; rw [pow_succ'] at hsum; omega
      · by_cases hmr1 : m + 1 - r ≤ 1
        · have hpow : 2 ^ (m + 1 - r) ≤ 2 := by
            have : m + 1 - r = 0 ∨ m + 1 - r = 1 := by omega
            rcases this with h | h <;> simp [h]
          omega
        · by_contra hlt
          push Not at hlt
          have hrm' : r ≤ m := by omega
          have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
            rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ']
          rw [hpow] at hgt hlt
          have h2le : 2 ≤ hammingNorm f := by
            have : 1 ≤ 2 ^ (m - r) := Nat.one_le_two_pow; omega
          obtain ⟨A, t, hpos₀, hle₀₁⟩ := exists_agl_split_pos_le h2le
          let g : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun x ↦ f (x ᵥ* A.val + t)
          change 0 < hammingNorm (rmSplit₀ g) at hpos₀
          change hammingNorm (rmSplit₀ g) ≤ hammingNorm (rmSplit₁ g) at hle₀₁
          have hg_mem : g ∈ rmCode (r : ℤ) (m + 1) := comp_affine_mem_rmCode A.val t hf
          have hg_norm : hammingNorm g = hammingNorm f := by
            have heq : g = fun x ↦ f ((rmAffineEquiv A t).toEquiv x) := by
              ext x; simp [g, rmAffineEquiv_apply]
            rw [heq, hammingNorm_comp_equiv]
          have hsplit := (mem_rmCode_succ_iff (r : ℤ) g).mp hg_mem
          have hsum := hammingNorm_eq_add_split g
          have hg₀_ne : rmSplit₀ g ≠ 0 := hammingNorm_pos_iff.mp hpos₀
          have hg₀_ge := le_hammingNorm_of_mem_rmCode hrm' hsplit.1 hg₀_ne
          have hg₀_eq : hammingNorm (rmSplit₀ g) = 2 ^ (m - r) := by
            by_contra hne
            have hih := reedMuller_no_weight_between_d_and_three_halves_d hrm' hsplit.1 (by omega)
            omega
          obtain ⟨L₀, _, hdim₀, hg₀_ind⟩ :=
            (mem_rmCode_and_hammingNorm_eq_iff hrm' (rmSplit₀ g)).mp ⟨hsplit.1, hg₀_eq⟩
          have hdim_pos : 0 < Module.finrank (ZMod 2) L₀.direction := by omega
          have hne_bot : L₀.direction ≠ ⊥ := fun hbot ↦ by
            rw [hbot, finrank_bot] at hdim_pos; omega
          obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          let v : Fin (m + 1) → ZMod 2 := Fin.cons 0 u
          have hv0 : v ≠ 0 := fun h ↦ hu0 <| by ext k; simpa [v] using congrFun h k.succ
          have hd_mem : discreteDeriv v g ∈ rmCode ((r - 1 : ℕ) : ℤ) (m + 1) := by
            have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [hcast]; exact discreteDeriv_mem_rmCode v hg_mem
          have hd_s0 : rmSplit₀ (discreteDeriv v g) = 0 := by
            have h0 := discreteDeriv_rmIndicator_eq_zero hu_mem
            rw [← hg₀_ind] at h0
            ext y
            have hcons : (Fin.cons (0 : ZMod 2) y : Fin (m + 1) → ZMod 2) + v =
                Fin.cons 0 (y + u) := by
              ext j; refine Fin.cases (by simp [v]) (fun k ↦ by simp [v]) j
            simpa [rmSplit₀_apply, discreteDeriv_apply, hcons] using congrFun h0 y
          have hd_s1 : rmSplit₁ (discreteDeriv v g) = discreteDeriv u (rmSplit₁ g) := by
            ext y
            have hcons : (Fin.cons (1 : ZMod 2) y : Fin (m + 1) → ZMod 2) + v =
                Fin.cons 1 (y + u) := by
              ext j; refine Fin.cases (by simp [v]) (fun k ↦ by simp [v]) j
            simp [rmSplit₁_apply, discreteDeriv_apply, hcons]
          have hd_norm : hammingNorm (discreteDeriv v g) < 2 ^ (m + 1 - (r - 1)) := by
            have hpow2 : 2 ^ (m + 1 - (r - 1)) = 4 * 2 ^ (m - r) := by
              rw [show m + 1 - (r - 1) = (m - r) + 2 by omega, pow_add]; ring
            have hle_d := hammingNorm_discreteDeriv_le u (rmSplit₁ g)
            rw [hammingNorm_eq_add_split, hd_s0, hammingNorm_zero, zero_add, hd_s1, hpow2]
            omega
          have hd_zero : discreteDeriv v g = 0 := by
            by_contra hne
            have hge := le_hammingNorm_of_mem_rmCode (by omega) hd_mem hne
            omega
          obtain ⟨_, q, hq_mem, hq_norm, _⟩ :=
            exists_quotient_of_discreteDeriv_eq_zero hv0 hg_mem hd_zero
          have hih := reedMuller_no_weight_between_d_and_three_halves_d hrm' hq_mem (by omega)
          omega

/-! ### 3. Small-weight classification for `m - r ≤ 4` and `4 * w(f) < 7 * 2 ^ (m - r)` -/

private lemma lift_two_flats_of_quotient {m r : ℕ}
    {A : GL (Fin (m + 1)) (ZMod 2)}
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2} {g : (Fin m → ZMod 2) → ZMod 2}
    (hg : ∀ x : Fin (m + 1) → ZMod 2, f (x ᵥ* A.val) = g (Fin.tail x))
    {L₁' L₂' : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL₁' : (L₁' : Set (Fin m → ZMod 2)).Nonempty)
    (hL₂' : (L₂' : Set (Fin m → ZMod 2)).Nonempty)
    (hinter' : ((L₁' ⊓ L₂' : AffineSubspace (ZMod 2) _) : Set (Fin m → ZMod 2)).Nonempty)
    (hdim₁' : Module.finrank (ZMod 2) L₁'.direction = m - r)
    (hdim₂' : Module.finrank (ZMod 2) L₂'.direction = m - r)
    (hdim_int' : Module.finrank (ZMod 2) (L₁' ⊓ L₂').direction = m - r - 2)
    (hrm : r ≤ m) (hmr : 2 ≤ m - r)
    (hsum : g = rmIndicator (L₁' : Set _) + rmIndicator (L₂' : Set _)) :
    ∃ L₁ L₂ : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2),
      (L₁ : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      (L₂ : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) _) : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L₁.direction = m + 1 - r ∧
      Module.finrank (ZMod 2) L₂.direction = m + 1 - r ∧
      Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m + 1 - r - 2 ∧
      f = rmIndicator (L₁ : Set _) + rmIndicator (L₂ : Set _) := by
  let e : (Fin (m + 1) → ZMod 2) ≃ᵃ[ZMod 2] (Fin (m + 1) → ZMod 2) := rmAffineEquiv A 0
  let M₁ := L₁'.comap (tailLinearMap m).toAffineMap
  let M₂ := L₂'.comap (tailLinearMap m).toAffineMap
  let L₁ := M₁.map e.toAffineMap
  let L₂ := M₂.map e.toAffineMap
  have hM₁_ne : (M₁ : Set (Fin (m + 1) → ZMod 2)).Nonempty :=
    ⟨Fin.cons (α := fun _ ↦ ZMod 2) 0 hL₁'.some, by
      rw [SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
        tailLinearMap_apply, Fin.tail_cons]
      exact hL₁'.some_mem⟩
  have hM₂_ne : (M₂ : Set (Fin (m + 1) → ZMod 2)).Nonempty :=
    ⟨Fin.cons (α := fun _ ↦ ZMod 2) 0 hL₂'.some, by
      rw [SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
        tailLinearMap_apply, Fin.tail_cons]
      exact hL₂'.some_mem⟩
  have hMint_eq : M₁ ⊓ M₂ = (L₁' ⊓ L₂').comap (tailLinearMap m).toAffineMap := by
    ext x; rfl
  have hMint_ne : ((M₁ ⊓ M₂ : AffineSubspace (ZMod 2) _) : Set (Fin (m + 1) → ZMod 2)).Nonempty :=
    ⟨Fin.cons (α := fun _ ↦ ZMod 2) 0 hinter'.some, by
      rw [hMint_eq, SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
        tailLinearMap_apply, Fin.tail_cons]
      exact hinter'.some_mem⟩
  refine ⟨L₁, L₂, hM₁_ne.image _, hM₂_ne.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_affineEquiv_inf]; exact hMint_ne.image _
  · rw [finrank_direction_map_affineEquiv, finrank_direction_comap_tail hL₁', hdim₁']; omega
  · rw [finrank_direction_map_affineEquiv, finrank_direction_comap_tail hL₂', hdim₂']; omega
  · rw [← map_affineEquiv_inf, finrank_direction_map_affineEquiv, hMint_eq,
      finrank_direction_comap_tail hinter', hdim_int']; omega
  · have hfg : (fun x ↦ f (e x)) = rmIndicator (M₁ : Set _) + rmIndicator (M₂ : Set _) := by
      classical
      ext x
      have hex : e x = x ᵥ* A.val := by simp [e, rmAffineEquiv_apply]
      rw [hex, hg x, hsum, Pi.add_apply, Pi.add_apply]
      simp [M₁, M₂, rmIndicator_apply]
    have hact : f = fun x ↦ (fun y ↦ f (e y)) (e.symm x) := by ext x; simp
    rw [hact, hfg]
    ext x
    simp only [Pi.add_apply]
    have h1 := congrFun (rmIndicator_comp_affineEquiv e.symm M₁) x
    have h2 := congrFun (rmIndicator_comp_affineEquiv e.symm M₂) x
    rw [h1, h2]; rfl

/-- Direct classification for `m - r = 2` and `hammingNorm f = 6`. -/
private lemma reedMuller_weight_six_codim_two {m : ℕ} (hm : 4 ≤ m)
    {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode ((m - 2 : ℕ) : ℤ) m) (hwt : hammingNorm f = 6) :
    ∃ L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
      (L₁ : Set (Fin m → ZMod 2)).Nonempty ∧ (L₂ : Set (Fin m → ZMod 2)).Nonempty ∧
      ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) _) : Set (Fin m → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L₁.direction = 2 ∧
      Module.finrank (ZMod 2) L₂.direction = 2 ∧
      Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = 0 ∧
      f = rmIndicator (L₁ : Set _) + rmIndicator (L₂ : Set _) := by
  let S : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ f x ≠ 0
  have hS_card : S.card = 6 := hwt
  have hsum_S : ∑ x ∈ S, x = 0 := by
    ext j; rw [Finset.sum_apply, Pi.zero_apply]
    have hcoord : (fun x : Fin m → ZMod 2 ↦ x j) ∈
        Submodule.euclideanDual (rmCode ((m - 2 : ℕ) : ℤ) m) := by
      rw [euclideanDual_rmCode, show (m : ℤ) - 1 - ((m - 2 : ℕ) : ℤ) = 1 by omega]
      exact coord_mem_rmCode_one j
    have hdot : f ⬝ᵥ (fun x : Fin m → ZMod 2 ↦ x j) = 0 := by
      rw [dotProduct_comm]; exact Submodule.mem_euclideanDual'.mp hcoord f hf
    have hsum_eq : ∑ x ∈ S, x j = f ⬝ᵥ (fun x : Fin m → ZMod 2 ↦ x j) := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ f x ≠ 0)]
      have hright : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ¬ f x ≠ 0),
          f x * x j = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have : f x = 0 := not_not.mp (Finset.mem_filter.mp hx).2; simp [this]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfx : f x = 1 := by
        rcases zmod2_eq_zero_or_one (f x) with h0 | h1
        · exact False.elim ((Finset.mem_filter.mp hx).2 h0)
        · exact h1
      rw [hfx, one_mul]
    rw [hsum_eq, hdot]
  let e : Fin 6 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let x : Fin 6 → (Fin m → ZMod 2) := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  have hx_mem : ∀ i : Fin 6, x i ∈ S := fun i ↦ (e i).2
  have hS_eq : (S : Set (Fin m → ZMod 2)) = Set.range x := by
    ext y; simp only [Finset.mem_coe, Set.mem_range]
    exact ⟨fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp [x]⟩, fun ⟨i, hi⟩ ↦ hi ▸ hx_mem i⟩
  have hx_sum : ∑ i : Fin 6, x i = 0 := by
    rw [← hsum_S]
    exact (Fintype.sum_equiv e (fun i ↦ (e i).1) (fun y : S ↦ y.1) (fun _ ↦ rfl)).trans
      (Finset.sum_coe_sort S (fun y ↦ y))
  let p := x 0
  let v : Fin 6 → (Fin m → ZMod 2) := fun i ↦ x i + p
  have hv_inj : Function.Injective v := fun i j h ↦ hx_inj <| by
    have := congrArg (· + p) h; simpa [v, add_assoc, zmod2_vec_add_self] using this
  have hv0 : v 0 = 0 := zmod2_vec_add_self p
  have hv_sum : v 1 + v 2 + v 3 + v 4 + v 5 = 0 := by
    have h6 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0 := by
      simpa [Fin.sum_univ_six, add_assoc] using hx_sum
    have haux : ∀ a b c d e f' : ZMod 2,
        a + b + c + d + e + f' = 0 →
        (b + a) + (c + a) + (d + a) + (e + a) + (f' + a) = 0 := by decide
    ext j
    have hj : x 0 j + x 1 j + x 2 j + x 3 j + x 4 j + x 5 j = 0 := by
      simpa [Pi.add_apply, add_assoc] using congrFun h6 j
    exact haux _ _ _ _ _ _ hj
  have hv_linind : LinearIndependent (ZMod 2) ![v 1, v 2, v 3, v 4] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum4 : c 0 • v 1 + c 1 • v 2 + c 2 • v 3 + c 3 • v 4 = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hcases : ∀ a b c' d : ZMod 2,
        a • v 1 + b • v 2 + c' • v 3 + d • v 4 = 0 → a = 0 ∧ b = 0 ∧ c' = 0 ∧ d = 0 := by
      intro a b c' d h
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c' with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one d with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [zero_smul, one_smul, zero_add] at h
        exact False.elim ((by decide : (4 : Fin 6) ≠ 0) (hv_inj (h.trans hv0.symm)))
      · simp only [zero_smul, one_smul, zero_add, add_zero] at h
        exact False.elim ((by decide : (3 : Fin 6) ≠ 0) (hv_inj (h.trans hv0.symm)))
      · simp only [zero_smul, one_smul, zero_add] at h
        exact False.elim
          ((by decide : (3 : Fin 6) ≠ 4) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, zero_add, add_zero] at h
        exact False.elim ((by decide : (2 : Fin 6) ≠ 0) (hv_inj (h.trans hv0.symm)))
      · simp only [zero_smul, one_smul, zero_add, add_zero] at h
        exact False.elim
          ((by decide : (2 : Fin 6) ≠ 4) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, zero_add, add_zero] at h
        exact False.elim
          ((by decide : (2 : Fin 6) ≠ 3) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, zero_add] at h
        have h15 : v 1 + v 5 = 0 := by
          have hr : v 1 + v 5 = (v 1 + v 2 + v 3 + v 4 + v 5) + (v 2 + v 3 + v 4) := by
            ext j; simp only [Pi.add_apply]; have := zmod2_add_self; grind
          rw [hr, hv_sum, h, add_zero]
        exact False.elim
          ((by decide : (1 : Fin 6) ≠ 5) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h15)))
      · simp only [zero_smul, one_smul, add_zero] at h
        exact False.elim ((by decide : (1 : Fin 6) ≠ 0) (hv_inj (h.trans hv0.symm)))
      · simp only [zero_smul, one_smul, add_zero] at h
        exact False.elim
          ((by decide : (1 : Fin 6) ≠ 4) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, add_zero] at h
        exact False.elim
          ((by decide : (1 : Fin 6) ≠ 3) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, add_zero] at h
        have h25 : v 2 + v 5 = 0 := by
          have hr : v 2 + v 5 = (v 1 + v 2 + v 3 + v 4 + v 5) + (v 1 + v 3 + v 4) := by
            ext j; simp only [Pi.add_apply]; have := zmod2_add_self; grind
          rw [hr, hv_sum, h, add_zero]
        exact False.elim
          ((by decide : (2 : Fin 6) ≠ 5) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h25)))
      · simp only [zero_smul, one_smul, add_zero] at h
        exact False.elim
          ((by decide : (1 : Fin 6) ≠ 2) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h)))
      · simp only [zero_smul, one_smul, add_zero] at h
        have h35 : v 3 + v 5 = 0 := by
          have hr : v 3 + v 5 = (v 1 + v 2 + v 3 + v 4 + v 5) + (v 1 + v 2 + v 4) := by
            ext j; simp only [Pi.add_apply]; have := zmod2_add_self; grind
          rw [hr, hv_sum, h, add_zero]
        exact False.elim
          ((by decide : (3 : Fin 6) ≠ 5) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h35)))
      · simp only [zero_smul, one_smul, add_zero] at h
        have h45 : v 4 + v 5 = 0 := by rw [h, zero_add] at hv_sum; exact hv_sum
        exact False.elim
          ((by decide : (4 : Fin 6) ≠ 5) (hv_inj ((zmod2_vec_add_eq_zero_iff _ _).mp h45)))
      · simp only [one_smul] at h
        rw [h, zero_add] at hv_sum
        exact False.elim ((by decide : (5 : Fin 6) ≠ 0) (hv_inj (hv_sum.trans hv0.symm)))
    obtain ⟨h0, h1, h2, h3⟩ := hcases (c 0) (c 1) (c 2) (c 3) hsum4
    intro i; fin_cases i <;> assumption
  let w₁ := v 1 + v 2 + v 3
  let w₂ := v 1 + v 2 + v 4
  let D₁ := Submodule.span (ZMod 2) (Set.range ![v 1, v 2])
  let D₂ := Submodule.span (ZMod 2) (Set.range ![w₁, w₂])
  let q := p + v 1 + v 2
  let L₁ : AffineSubspace (ZMod 2) (Fin m → ZMod 2) := AffineSubspace.mk' p D₁
  let L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2) := AffineSubspace.mk' q D₂
  have hqL₁ : q ∈ L₁ := by
    change q -ᵥ p ∈ D₁
    have hsub : q -ᵥ p = v 1 + v 2 := by
      simp only [q, vsub_eq_sub, zmod2_vec_sub_eq_add]
      ext j; simp only [Pi.add_apply]; have := zmod2_add_self (p j); grind
    rw [hsub]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hqL₂ : q ∈ L₂ := AffineSubspace.self_mem_mk' q D₂
  have hlin1 : LinearIndependent (ZMod 2) ![v 1, v 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h4 : ∑ i : Fin 4, (![c 0, c 1, 0, 0] i) • (![v 1, v 2, v 3, v 4] i) = 0 := by
      simpa [Fin.sum_univ_four, Fin.sum_univ_two] using hc
    have h0 := (Fintype.linearIndependent_iff.mp hv_linind) ![c 0, c 1, 0, 0] h4
    intro i; fin_cases i
    · exact h0 0
    · exact h0 1
  have hlin2 : LinearIndependent (ZMod 2) ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h4 :
        ∑ i : Fin 4, (![c 0 + c 1, c 0 + c 1, c 0, c 1] i) • (![v 1, v 2, v 3, v 4] i) = 0 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, w₁, w₂] at hc ⊢
      rw [← hc]; module
    have h0 := (Fintype.linearIndependent_iff.mp hv_linind) ![c 0 + c 1, c 0 + c 1, c 0, c 1] h4
    intro i; fin_cases i
    · exact h0 2
    · exact h0 3
  have hD_inf : D₁ ⊓ D₂ = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨hu1, hu2⟩
    change u ∈ Submodule.span (ZMod 2) (Set.range ![v 1, v 2]) at hu1
    change u ∈ Submodule.span (ZMod 2) (Set.range ![w₁, w₂]) at hu2
    rw [Submodule.mem_span_range_iff_exists_fun] at hu1 hu2
    rcases hu1 with ⟨a, rfl⟩; rcases hu2 with ⟨b, hb⟩
    have h4 : ∑ i : Fin 4,
        (![a 0 + b 0 + b 1, a 1 + b 0 + b 1, b 0, b 1] i) • (![v 1, v 2, v 3, v 4] i) = 0 := by
      have hdiff : ∑ i : Fin 2, a i • ![v 1, v 2] i + ∑ i : Fin 2, b i • ![w₁, w₂] i = 0 := by
        rw [hb, zmod2_vec_add_self]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, w₁, w₂] at hdiff ⊢
      rw [← hdiff]; module
    have h0 := (Fintype.linearIndependent_iff.mp hv_linind)
      ![a 0 + b 0 + b 1, a 1 + b 0 + b 1, b 0, b 1] h4
    have hb0 : b 0 = 0 := h0 2
    have hb1 : b 1 = 0 := h0 3
    rw [← hb]; simp [Fin.sum_univ_two, hb0, hb1]
  have hL₁_set : (L₁ : Set (Fin m → ZMod 2)) = {x 0, x 1, x 2, q} := by
    ext y
    simp only [SetLike.mem_coe, L₁, AffineSubspace.mem_mk', vsub_eq_sub, zmod2_vec_sub_eq_add,
      D₁, Submodule.mem_span_range_iff_exists_fun, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha⟩
      have hy : y = p + a 0 • v 1 + a 1 • v 2 := by
        have := congrArg (· + p) ha
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
        ext j; have hj := congrFun this j
        simp only [Pi.add_apply] at hj ⊢; have := zmod2_add_self (p j); grind
      rcases zmod2_eq_zero_or_one (a 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (a 1) with h1 | h1 <;>
        simp only [h0, h1, zero_smul, one_smul, add_zero] at hy
      · exact Or.inl hy
      · right; right; left; rw [hy]; simp only [v, p]; ext j; simp only [Pi.add_apply]
        have := zmod2_add_self (x 0 j); grind
      · right; left; rw [hy]; simp only [v, p]; ext j; simp only [Pi.add_apply]
        have := zmod2_add_self (x 0 j); grind
      · right; right; right; exact hy
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![0, 0], by simp [Fin.sum_univ_two, p, zmod2_vec_add_self]⟩
      · exact ⟨![1, 0], by simp [Fin.sum_univ_two, v, p]⟩
      · exact ⟨![0, 1], by simp [Fin.sum_univ_two, v, p]⟩
      · exact ⟨![1, 1], by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, q]
          ext j; simp only [Pi.add_apply]; have := zmod2_add_self (p j); grind⟩
  have hL₂_set : (L₂ : Set (Fin m → ZMod 2)) = {q, x 3, x 4, x 5} := by
    ext y
    simp only [SetLike.mem_coe, L₂, AffineSubspace.mem_mk', vsub_eq_sub, zmod2_vec_sub_eq_add,
      D₂, Submodule.mem_span_range_iff_exists_fun, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, hb⟩
      have hy : y = q + b 0 • w₁ + b 1 • w₂ := by
        have := congrArg (· + q) hb
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
        ext j; have hj := congrFun this j
        simp only [Pi.add_apply] at hj ⊢; have := zmod2_add_self (q j); grind
      rcases zmod2_eq_zero_or_one (b 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (b 1) with h1 | h1 <;>
        simp only [h0, h1, zero_smul, one_smul, add_zero] at hy
      · exact Or.inl hy
      · right; right; left; rw [hy]; ext j
        simp only [q, w₂, v, p, Pi.add_apply]; have := zmod2_add_self; grind
      · right; left; rw [hy]; ext j
        simp only [q, w₁, v, p, Pi.add_apply]; have := zmod2_add_self; grind
      · right; right; right; rw [hy]; ext j
        have hs := congrFun hv_sum j
        simp only [q, w₁, w₂, v, p, Pi.add_apply, Pi.zero_apply] at hs ⊢
        have := zmod2_add_self; grind
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![0, 0], by simp [Fin.sum_univ_two, zmod2_vec_add_self]⟩
      · exact ⟨![1, 0], by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
            zero_smul, add_zero]
          ext j; simp only [q, w₁, v, p, Pi.add_apply]; have := zmod2_add_self; grind⟩
      · exact ⟨![0, 1], by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
            zero_smul, zero_add]
          ext j; simp only [q, w₂, v, p, Pi.add_apply]; have := zmod2_add_self; grind⟩
      · exact ⟨![1, 1], by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
          ext j; have hs := congrFun hv_sum j
          simp only [q, w₁, w₂, v, p, Pi.add_apply, Pi.zero_apply] at hs ⊢
          have := zmod2_add_self; grind⟩
  have hq_not_mem : q ∉ Set.range x := by
    rintro ⟨i, hi⟩
    have hq' : v i = v 1 + v 2 := by
      change x i + p = v 1 + v 2
      rw [hi]
      ext j; simp only [q, Pi.add_apply]; have := zmod2_add_self (p j); grind
    fin_cases i
    · change v 0 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hlin1) ![1, 1] (by
        simpa [Fin.sum_univ_two, hv0] using hq'.symm)
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 0)
    · change v 1 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hlin1) ![0, 1] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul,
          zero_add]
        ext j; have hj := congrFun hq' j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
        have := zmod2_add_self (v 1 j); grind)
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 1)
    · change v 2 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hlin1) ![1, 0] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul,
          add_zero]
        ext j; have hj := congrFun hq' j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
        have := zmod2_add_self (v 2 j); grind)
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 0)
    · change v 3 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hv_linind) ![1, 1, 1, 0] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_smul, zero_smul, add_zero]
        rw [← hq', zmod2_vec_add_self])
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 0)
    · change v 4 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hv_linind) ![1, 1, 0, 1] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_smul, zero_smul, add_zero]
        rw [← hq', zmod2_vec_add_self])
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 0)
    · change v 5 = v 1 + v 2 at hq'
      have h0 := (Fintype.linearIndependent_iff.mp hv_linind) ![0, 0, 1, 1] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_smul, zero_smul, zero_add]
        ext j; have hs := congrFun hv_sum j; have hj := congrFun hq' j
        simp only [Pi.add_apply, Pi.zero_apply] at hs hj ⊢
        have := zmod2_add_self; grind)
      exact (by decide : (1 : ZMod 2) ≠ 0) (h0 2)
  refine ⟨L₁, L₂, ⟨p, AffineSubspace.self_mem_mk' p D₁⟩, ⟨q, hqL₂⟩, ⟨q, hqL₁, hqL₂⟩, ?_, ?_, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_eq_card hlin1, Fintype.card_fin]
  · rw [AffineSubspace.direction_mk', finrank_span_eq_card hlin2, Fintype.card_fin]
  · rw [AffineSubspace.direction_inf_of_mem_inf (show q ∈ L₁ ⊓ L₂ from ⟨hqL₁, hqL₂⟩),
      AffineSubspace.direction_mk', AffineSubspace.direction_mk', hD_inf, finrank_bot]
  · rw [rmIndicator_add, ← rmIndicator_support_eq f]
    congr 1; rw [hL₁_set, hL₂_set]
    have hsupp : {y | f y ≠ 0} = (S : Set (Fin m → ZMod 2)) := by ext y; simp [S]
    rw [hsupp, hS_eq]
    ext y
    simp only [Set.mem_range, Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hne_q : x i ≠ q := fun h ↦ hq_not_mem ⟨i, h⟩
      fin_cases i
      · exact Or.inl ⟨Or.inl rfl, by
          rintro (h | h | h | h)
          · exact hne_q h
          · exact (by decide : (0 : Fin 6) ≠ 3) (hx_inj h)
          · exact (by decide : (0 : Fin 6) ≠ 4) (hx_inj h)
          · exact (by decide : (0 : Fin 6) ≠ 5) (hx_inj h)⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), by
          rintro (h | h | h | h)
          · exact hne_q h
          · exact (by decide : (1 : Fin 6) ≠ 3) (hx_inj h)
          · exact (by decide : (1 : Fin 6) ≠ 4) (hx_inj h)
          · exact (by decide : (1 : Fin 6) ≠ 5) (hx_inj h)⟩
      · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by
          rintro (h | h | h | h)
          · exact hne_q h
          · exact (by decide : (2 : Fin 6) ≠ 3) (hx_inj h)
          · exact (by decide : (2 : Fin 6) ≠ 4) (hx_inj h)
          · exact (by decide : (2 : Fin 6) ≠ 5) (hx_inj h)⟩
      · exact Or.inr ⟨Or.inr (Or.inl rfl), by
          rintro (h | h | h | h)
          · exact (by decide : (3 : Fin 6) ≠ 0) (hx_inj h)
          · exact (by decide : (3 : Fin 6) ≠ 1) (hx_inj h)
          · exact (by decide : (3 : Fin 6) ≠ 2) (hx_inj h)
          · exact hne_q h⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), by
          rintro (h | h | h | h)
          · exact (by decide : (4 : Fin 6) ≠ 0) (hx_inj h)
          · exact (by decide : (4 : Fin 6) ≠ 1) (hx_inj h)
          · exact (by decide : (4 : Fin 6) ≠ 2) (hx_inj h)
          · exact hne_q h⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), by
          rintro (h | h | h | h)
          · exact (by decide : (5 : Fin 6) ≠ 0) (hx_inj h)
          · exact (by decide : (5 : Fin 6) ≠ 1) (hx_inj h)
          · exact (by decide : (5 : Fin 6) ≠ 2) (hx_inj h)
          · exact hne_q h⟩
    · rintro (⟨h1, hnot⟩ | ⟨h2, hnot⟩)
      · rcases h1 with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact False.elim (hnot (Or.inl rfl))
      · rcases h2 with rfl | rfl | rfl | rfl
        · exact False.elim (hnot (Or.inr (Or.inr (Or.inr rfl))))
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩

/-- Subcase A for `m - r = 3`: if `w(g₀) = w(g₁) = 6` in `RM(r, m + 1)` with `m - r = 2`,
then `g` has a nonzero period `(1, b)`. -/
private lemma exists_period_of_split_six_six {m r : ℕ} (hmr : m - r = 2) (hr : 2 ≤ r)
    {g : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hg : g ∈ rmCode (r : ℤ) (m + 1))
    (h0 : hammingNorm (rmSplit₀ g) = 6) (h1 : hammingNorm (rmSplit₁ g) = 6) :
    ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧ discreteDeriv v g = 0 := by
  have hsplit := (mem_rmCode_succ_iff (r : ℤ) g).mp hg
  set g₀ := rmSplit₀ g
  set g₁ := rmSplit₁ g
  have hg₁_mem : g₁ ∈ rmCode (r : ℤ) m := by
    have hle := rmCode_mono (show (r : ℤ) - 1 ≤ r by omega) m hsplit.2
    have heq : g₁ = g₀ + (g₀ + g₁) := by ext x; simp [Pi.add_apply, ← add_assoc, zmod2_add_self]
    rw [heq]; exact Submodule.add_mem _ hsplit.1 hle
  obtain ⟨p₀, hp₀⟩ : ∃ x, g₀ x ≠ 0 := by
    by_contra hall; push Not at hall
    rw [show g₀ = 0 from funext hall, hammingNorm_zero] at h0; omega
  obtain ⟨p₁, hp₁⟩ : ∃ x, g₁ x ≠ 0 := by
    by_contra hall; push Not at hall
    rw [show g₁ = 0 from funext hall, hammingNorm_zero] at h1; omega
  let a := p₀ + p₁
  let g₁' : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ g₁ (x + a)
  let ha := g₀ + g₁'
  have hha_mem : ha ∈ rmCode ((r - 1 : ℕ) : ℤ) m := by
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hcast]
    have hda : discreteDeriv a g₁ ∈ rmCode ((r : ℤ) - 1) m := discreteDeriv_mem_rmCode a hg₁_mem
    have heq : ha = (g₀ + g₁) + discreteDeriv a g₁ := by
      ext x; simp only [ha, g₁', Pi.add_apply, discreteDeriv_apply]
      rw [add_assoc (g₀ x), ← add_assoc (g₁ x), zmod2_add_self, zero_add]
    rw [heq]; exact Submodule.add_mem _ hsplit.2 hda
  have hg₁'_norm : hammingNorm g₁' = 6 := by
    let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      { toFun := (· + a), invFun := (· + a)
        left_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self]
        right_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self] }
    rw [show g₁' = fun x ↦ g₁ (e x) from rfl, hammingNorm_comp_equiv e g₁, h1]
  have htri := hammingNorm_add_add_two_mul_card_support_inter g₀ g₁'
  rw [h0, hg₁'_norm] at htri
  have hp₀_inter : p₀ ∈ Finset.univ.filter fun x ↦ g₀ x ≠ 0 ∧ g₁' x ≠ 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g₁', a]
    have heq : p₀ + (p₀ + p₁) = p₁ := by rw [← add_assoc, zmod2_vec_add_self, zero_add]
    rw [heq]; exact ⟨hp₀, hp₁⟩
  have hI_pos : 1 ≤ (Finset.univ.filter fun x ↦ g₀ x ≠ 0 ∧ g₁' x ≠ 0).card :=
    Finset.card_pos.mpr ⟨p₀, hp₀_inter⟩
  have hha_le : hammingNorm ha ≤ 10 := by change hammingNorm (g₀ + g₁') ≤ 10; omega
  have hpow3 : 2 ^ (m - (r - 1)) = 8 := by rw [show m - (r - 1) = 3 by omega]; norm_num
  have hperiod_of_eq : ∀ b : Fin m → ZMod 2, (∀ x, g₀ x = g₁ (x + b)) →
      ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧ discreteDeriv v g = 0 := by
    intro b hb
    refine ⟨Fin.cons 1 b, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0), ?_⟩
    ext x; rw [discreteDeriv_apply, Pi.zero_apply]
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
    · have hcons0 : (Fin.cons (0 : ZMod 2) (Fin.tail x) : Fin (m + 1) → ZMod 2) = x := by
        rw [← hx0]; exact Fin.cons_self_tail x
      have hcons1 : x + Fin.cons (1 : ZMod 2) b = Fin.cons 1 (Fin.tail x + b) := by
        rw [← hcons0]; ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
      have hbx := hb (Fin.tail x)
      simp only [g₀, g₁, rmSplit₀_apply, rmSplit₁_apply] at hbx
      rw [hcons1, ← hcons0, Fin.tail_cons, hbx, zmod2_add_self]
    · have hcons1 : (Fin.cons (1 : ZMod 2) (Fin.tail x) : Fin (m + 1) → ZMod 2) = x := by
        rw [← hx1]; exact Fin.cons_self_tail x
      have hcons0 : x + Fin.cons (1 : ZMod 2) b = Fin.cons 0 (Fin.tail x + b) := by
        rw [← hcons1]; ext j; refine Fin.cases (by simp [zmod2_add_self]) (fun k ↦ by simp) j
      have hbx := hb (Fin.tail x + b)
      simp only [g₀, g₁, rmSplit₀_apply, rmSplit₁_apply] at hbx
      rw [add_assoc, zmod2_vec_add_self, add_zero] at hbx
      rw [hcons0, ← hcons1, Fin.tail_cons, hbx, zmod2_add_self]
  by_cases hha0 : ha = 0
  · exact hperiod_of_eq a fun x ↦ (zmod2_add_eq_zero_iff _ _).mp (congrFun hha0 x)
  · have hha_ge := le_hammingNorm_of_mem_rmCode (by omega) hha_mem hha0
    rw [hpow3] at hha_ge
    have hha_eq : hammingNorm ha = 8 := by
      by_contra hne
      have hgap := reedMuller_no_weight_between_d_and_three_halves_d (by omega) hha_mem (by omega)
      rw [hpow3] at hgap; omega
    obtain ⟨M, _, _, hha_ind⟩ :=
      (mem_rmCode_and_hammingNorm_eq_iff (by omega) ha).mp ⟨hha_mem, hpow3 ▸ hha_eq⟩
    let S₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ g₀ x ≠ 0
    let S₁' : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ g₁' x ≠ 0
    have hI_card : (S₀ ∩ S₁').card = 2 := by
      have heq : S₀ ∩ S₁' = Finset.univ.filter fun x ↦ g₀ x ≠ 0 ∧ g₁' x ≠ 0 := by
        ext x; simp [S₀, S₁']
      rw [heq]; change (Finset.univ.filter fun x ↦ g₀ x ≠ 0 ∧ g₁' x ≠ 0).card = 2
      have : hammingNorm (g₀ + g₁') = 8 := hha_eq; omega
    obtain ⟨p, p', hpp', hI_eq⟩ := Finset.card_eq_two.mp hI_card
    let T := S₀ \ S₁'
    have hT_card : T.card = 4 := by
      have h1' := Finset.card_sdiff_add_card_inter S₀ S₁'
      change T.card + (S₀ ∩ S₁').card = S₀.card at h1'
      have hS0 : S₀.card = 6 := h0
      rw [hS0, hI_card] at h1'; omega
    have hsum_S₀ : ∑ x ∈ S₀, x = 0 := by
      ext j; rw [Finset.sum_apply, Pi.zero_apply]
      have hcoord : (fun x : Fin m → ZMod 2 ↦ x j) ∈
          Submodule.euclideanDual (rmCode (r : ℤ) m) := by
        rw [euclideanDual_rmCode, show (m : ℤ) - 1 - (r : ℤ) = 1 by omega]
        exact coord_mem_rmCode_one j
      have hdot := Submodule.mem_euclideanDual'.mp hcoord g₀ hsplit.1
      have hsum_eq : ∑ x ∈ S₀, x j = g₀ ⬝ᵥ (fun x : Fin m → ZMod 2 ↦ x j) := by
        rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ g₀ x ≠ 0)]
        have hright : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ ¬ g₀ x ≠ 0),
            g₀ x * x j = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have : g₀ x = 0 := not_not.mp (Finset.mem_filter.mp hx).2; simp [this]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx : g₀ x = 1 := by
          rcases zmod2_eq_zero_or_one (g₀ x) with h0' | h1'
          · exact False.elim ((Finset.mem_filter.mp hx).2 h0')
          · exact h1'
        rw [hfx, one_mul]
      rw [hsum_eq, dotProduct_comm, hdot]
    let u := p + p'
    have hu0 : u ≠ 0 := fun h ↦ hpp' ((zmod2_vec_add_eq_zero_iff p p').mp h)
    have hsum_T : ∑ x ∈ T, x = u := by
      have hT_eq : S₀ \ (S₀ ∩ S₁') = T := by ext x; simp [T]
      have hpart := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S₀) (s₂ := S₁')) (f := id)
      simp only [id_eq] at hpart
      rw [hT_eq, hsum_S₀, hI_eq, Finset.sum_pair hpp'] at hpart
      exact (zmod2_vec_add_eq_zero_iff _ _).mp hpart
    have hM_iff : ∀ x : Fin m → ZMod 2, x ∈ M ↔ (x ∈ S₀ ∧ x ∉ S₁') ∨ (x ∈ S₁' ∧ x ∉ S₀) := by
      intro x
      have : ha x ≠ 0 ↔ x ∈ M := by rw [congrFun hha_ind x]; simp
      rw [← this]
      simp only [ha, Pi.add_apply, S₀, S₁', Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (g₀ x) with h0' | h0' <;>
        rcases zmod2_eq_zero_or_one (g₁' x) with h1' | h1' <;>
        simp [h0', h1', zmod2_add_self]
    have hT_sub_M : ∀ x ∈ T, x ∈ M := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx; exact (hM_iff x).mpr (Or.inl hx)
    have hu_dir : u ∈ M.direction := by
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hu_eq : u = ∑ x ∈ T, (x -ᵥ t₀) := by
        rw [← hsum_T]
        have : ∑ x ∈ T, (x -ᵥ t₀) = ∑ x ∈ T, x + ∑ _x ∈ T, t₀ := by
          simp only [vsub_eq_sub, zmod2_vec_sub_eq_add, Finset.sum_add_distrib]
        rw [this, Finset.sum_const, hT_card]
        have h4 : (4 : ℕ) • t₀ = 0 := by
          ext j; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
          rcases zmod2_eq_zero_or_one (t₀ j) with h | h
          · simp [h]
          · rw [h]; decide
        rw [h4, add_zero]
      rw [hu_eq]
      exact Submodule.sum_mem _ fun x hx ↦
        AffineSubspace.vsub_mem_direction (hT_sub_M x hx) (hT_sub_M t₀ ht₀)
    have hT_disj : ∀ x ∈ T, x + u ∉ T := by
      intro x hx hxu
      have hne : x ≠ x + u := fun h ↦ hu0 <| by
        have := congrArg (x + ·) h; simpa [← add_assoc, zmod2_vec_add_self] using this.symm
      have hpair_sub : ({x, x + u} : Finset _) ⊆ T := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hrem_card : (T \ {x, x + u}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne, hT_card]
      obtain ⟨y, z, hyz, hrem⟩ := Finset.card_eq_two.mp hrem_card
      have hsum_split : ∑ t ∈ T \ {x, x + u}, t + ∑ t ∈ ({x, x + u} : Finset _), t = u := by
        rw [Finset.sum_sdiff hpair_sub, hsum_T]
      rw [hrem, Finset.sum_pair hyz, Finset.sum_pair hne] at hsum_split
      have hxu_sum : x + (x + u) = u := by rw [← add_assoc, zmod2_vec_add_self, zero_add]
      rw [hxu_sum] at hsum_split
      have hyz0 : y + z = 0 := by
        have := congrArg (· + u) hsum_split; simpa [add_assoc, zmod2_vec_add_self] using this
      exact hyz ((zmod2_vec_add_eq_zero_iff y z).mp hyz0)
    have hT_map : T.image (· + u) = S₁' \ S₀ := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
        have hxM : x + u ∈ M := by
          simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction hu_dir (hT_sub_M x hxT)
        rcases (hM_iff (x + u)).mp hxM with h1' | h2'
        · exact False.elim (hT_disj x hxT (Finset.mem_sdiff.mpr h1'))
        · exact Finset.mem_sdiff.mpr h2'
      · rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ by
          have := congrArg (· + u) h; simpa [add_assoc, zmod2_vec_add_self] using this), hT_card]
        have h1' := Finset.card_sdiff_add_card_inter S₁' S₀
        have hS1' : S₁'.card = 6 := hg₁'_norm
        rw [Finset.inter_comm, hI_card, hS1'] at h1'; omega
    refine hperiod_of_eq (a + u) fun x ↦ ?_
    have hshift : g₁ (x + (a + u)) = g₁' (x + u) := by simp [g₁', add_assoc, add_comm a u]
    rw [hshift]
    have hmem_iff : x ∈ S₀ ↔ x + u ∈ S₁' := by
      constructor
      · intro hx0
        by_cases hx1 : x ∈ S₁'
        · have hxI : x ∈ ({p, p'} : Finset _) := hI_eq ▸ Finset.mem_inter.mpr ⟨hx0, hx1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
          have hxuI : x + u ∈ S₀ ∩ S₁' := by
            rw [hI_eq]
            rcases hxI with hxp | hxp'
            · have heq : x + u = p' := by
                rw [hxp]; ext j; simp only [u, Pi.add_apply]; have := zmod2_add_self; grind
              rw [heq]; simp
            · have heq : x + u = p := by
                rw [hxp']; ext j; simp only [u, Pi.add_apply]; have := zmod2_add_self; grind
              rw [heq]; simp
          exact (Finset.mem_inter.mp hxuI).2
        · have hmem : x + u ∈ S₁' \ S₀ :=
            hT_map ▸ Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx0, hx1⟩)
          exact (Finset.mem_sdiff.mp hmem).1
      · intro hxu1
        by_cases hxu0 : x + u ∈ S₀
        · have hxuI : x + u ∈ ({p, p'} : Finset _) := hI_eq ▸ Finset.mem_inter.mpr ⟨hxu0, hxu1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxuI
          have hxI : x ∈ S₀ ∩ S₁' := by
            rw [hI_eq]
            rcases hxuI with h | h
            · have heq : x = p' := by
                ext j; have hj := congrFun h j; simp only [u, Pi.add_apply] at hj ⊢
                have := zmod2_add_self; grind
              rw [heq]; simp
            · have heq : x = p := by
                ext j; have hj := congrFun h j; simp only [u, Pi.add_apply] at hj ⊢
                have := zmod2_add_self; grind
              rw [heq]; simp
          exact (Finset.mem_inter.mp hxI).1
        · have hmem : x + u ∈ T.image (· + u) := hT_map.symm ▸ Finset.mem_sdiff.mpr ⟨hxu1, hxu0⟩
          rcases Finset.mem_image.mp hmem with ⟨y, hyT, hyx⟩
          have hy : y = x := by
            have := congrArg (· + u) hyx; simpa [add_assoc, zmod2_vec_add_self] using this
          subst hy; exact (Finset.mem_sdiff.mp hyT).1
    rcases zmod2_eq_zero_or_one (g₀ x) with h0' | h0' <;>
      rcases zmod2_eq_zero_or_one (g₁' (x + u)) with h1' | h1'
    · rw [h0', h1']
    · exact False.elim ((by simp [S₀, h0'] : x ∉ S₀) (hmem_iff.mpr (by simp [S₁', h1'])))
    · exact False.elim ((by simp [S₁', h1'] : x + u ∉ S₁') (hmem_iff.mp (by simp [S₀, h0'])))
    · rw [h0', h1']

/-- Subcase B: when `rmSplit₀ g` is an `(m - r)`-flat indicator and
`hammingNorm (rmSplit₁ g) = 2 * d' + k` with `3 * k < d'`, some nonzero `u ∈ L₀.direction`
satisfies `discreteDeriv u (rmSplit₁ g) = 0`. -/
private lemma exists_period_of_split_flat {m r k : ℕ} (hrm : r ≤ m) (hr : 2 ≤ r) (hmr : 2 ≤ m - r)
    (hk : 3 * k < 2 ^ (m - r))
    {g : (Fin (m + 1) → ZMod 2) → ZMod 2} (hg : g ∈ rmCode (r : ℤ) (m + 1))
    {L₀ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL₀ : (L₀ : Set (Fin m → ZMod 2)).Nonempty)
    (hdim₀ : Module.finrank (ZMod 2) L₀.direction = m - r)
    (hg₀ : rmSplit₀ g = rmIndicator (L₀ : Set (Fin m → ZMod 2)))
    (hg₁_norm : hammingNorm (rmSplit₁ g) = 2 * 2 ^ (m - r) + k) :
    ∃ u ∈ L₀.direction, u ≠ 0 ∧ discreteDeriv u (rmSplit₁ g) = 0 := by
  classical
  by_contra hall; push Not at hall
  set d' := 2 ^ (m - r)
  have hsplit := (mem_rmCode_succ_iff (r : ℤ) g).mp hg
  set g₀ := rmSplit₀ g
  set g₁ := rmSplit₁ g
  have hdu : ∀ u ∈ L₀.direction, u ≠ 0 →
      ∃ M : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (M : Set (Fin m → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) M.direction = m - (r - 2) ∧
        discreteDeriv u g₁ = rmIndicator (M : Set _) ∧
        (Finset.univ.filter fun x ↦ g₁ x ≠ 0 ∧ g₁ (x + u) ≠ 0).card = k := by
    intro u hu hu0
    have hdu_mem : discreteDeriv u g₁ ∈ rmCode ((r - 2 : ℕ) : ℤ) m := by
      have hcast : ((r - 2 : ℕ) : ℤ) = ((r : ℤ) - 1) - 1 := by omega
      rw [hcast]
      have hd_sum := discreteDeriv_mem_rmCode u hsplit.2
      rw [discreteDeriv_add, show g₀ = rmIndicator (L₀ : Set _) from hg₀,
        discreteDeriv_rmIndicator_eq_zero hu, zero_add] at hd_sum
      exact hd_sum
    have hdu_ne := hall u hu hu0
    have hpow4 : 2 ^ (m - (r - 2)) = 4 * d' := by
      rw [show m - (r - 2) = (m - r) + 2 by omega, pow_add]; ring
    have hdu_ge := le_hammingNorm_of_mem_rmCode (by omega) hdu_mem hdu_ne
    have hdu_id := hammingNorm_discreteDeriv_add_two_mul u g₁
    rw [hg₁_norm] at hdu_id
    have hdu_eq : hammingNorm (discreteDeriv u g₁) = 4 * d' := by
      by_contra hne
      have hgap := reedMuller_no_weight_between_d_and_three_halves_d (by omega) hdu_mem (by omega)
      rw [hpow4] at hgap; omega
    obtain ⟨M, hM_ne, hM_dim, hM_eq⟩ :=
      (mem_rmCode_and_hammingNorm_eq_iff (by omega) (discreteDeriv u g₁)).mp
        ⟨hdu_mem, hpow4.symm ▸ hdu_eq⟩
    exact ⟨M, hM_ne, hM_dim, hM_eq, by omega⟩
  have hcard_dir : 4 ≤ Fintype.card L₀.direction := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim₀]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by norm_num) hmr
  have hcard_nz : 2 ≤ (Finset.univ.filter fun x : L₀.direction ↦ x ≠ 0).card := by
    have h1 : (Finset.univ.filter fun x : L₀.direction ↦ x = 0).card = 1 := by
      rw [Finset.filter_eq' Finset.univ 0]; simp
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset L₀.direction)) (p := fun x ↦ x = 0)
    have hne_eq : (Finset.univ.filter fun x : L₀.direction ↦ x ≠ 0) =
        (Finset.univ.filter fun x : L₀.direction ↦ ¬ x = 0) := rfl
    rw [Finset.card_univ] at hsum; rw [hne_eq]; omega
  obtain ⟨⟨u, hu⟩, hu_mem, ⟨v, hv⟩, hv_mem, huv⟩ :=
    Finset.one_lt_card.mp (show 1 < (Finset.univ.filter fun x : L₀.direction ↦ x ≠ 0).card by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    Subtype.mk.injEq] at hu_mem hv_mem huv
  have hu0 : u ≠ 0 := fun h ↦ hu_mem (Subtype.ext h)
  have hv0 : v ≠ 0 := fun h ↦ hv_mem (Subtype.ext h)
  let w := u + v
  have hw : w ∈ L₀.direction := Submodule.add_mem _ hu hv
  have hw0 : w ≠ 0 := fun h ↦ huv ((zmod2_vec_add_eq_zero_iff u v).mp h)
  obtain ⟨Mu, hMu_ne, hMu_dim, hMu_eq, _⟩ := hdu u hu hu0
  obtain ⟨Mv, hMv_ne, hMv_dim, hMv_eq, _⟩ := hdu v hv hv0
  obtain ⟨Mw, hMw_ne, hMw_dim, hMw_eq, hMw_k⟩ := hdu w hw hw0
  have hadd_uv : discreteDeriv u g₁ + discreteDeriv v g₁ = fun x ↦ discreteDeriv w g₁ (x + u) := by
    ext x
    simp only [Pi.add_apply, discreteDeriv_apply]
    have hxw : x + u + w = x + v := by
      simp only [w]; ext j; simp only [Pi.add_apply]; have := zmod2_add_self; grind
    rw [hxw]
    have := zmod2_add_self (g₁ x); grind
  have hadd_norm :
      hammingNorm (rmIndicator (Mu : Set (Fin m → ZMod 2)) +
        rmIndicator (Mv : Set (Fin m → ZMod 2))) = 4 * d' := by
    let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      { toFun := (· + u), invFun := (· + u)
        left_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self]
        right_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self] }
    rw [← hMu_eq, ← hMv_eq, hadd_uv,
      show (fun x ↦ discreteDeriv w g₁ (x + u)) = (fun x ↦ discreteDeriv w g₁ (e x)) from rfl,
      hammingNorm_comp_equiv e, hMw_eq, hammingNorm_rmIndicator,
      ncard_affineSubspace_eq_pow_finrank_direction hMw_ne, hMw_dim,
      show m - (r - 2) = (m - r) + 2 by omega, pow_add]; ring
  have hMu_norm : hammingNorm (rmIndicator (Mu : Set (Fin m → ZMod 2))) = 4 * d' := by
    rw [hammingNorm_rmIndicator, ncard_affineSubspace_eq_pow_finrank_direction hMu_ne, hMu_dim,
      show m - (r - 2) = (m - r) + 2 by omega, pow_add]; ring
  have hMv_norm : hammingNorm (rmIndicator (Mv : Set (Fin m → ZMod 2))) = 4 * d' := by
    rw [hammingNorm_rmIndicator, ncard_affineSubspace_eq_pow_finrank_direction hMv_ne, hMv_dim,
      show m - (r - 2) = (m - r) + 2 by omega, pow_add]; ring
  have htri_uv := hammingNorm_add_add_two_mul_card_support_inter
    (rmIndicator (Mu : Set (Fin m → ZMod 2))) (rmIndicator (Mv : Set (Fin m → ZMod 2)))
  rw [hadd_norm, hMu_norm, hMv_norm] at htri_uv
  let K : AffineSubspace (ZMod 2) (Fin m → ZMod 2) := Mu ⊓ Mv
  have hK_ncard : (K : Set (Fin m → ZMod 2)).ncard = 2 * d' := by
    have hset : (K : Set (Fin m → ZMod 2)) =
        (Finset.univ.filter fun x ↦ rmIndicator (Mu : Set (Fin m → ZMod 2)) x ≠ 0 ∧
          rmIndicator (Mv : Set (Fin m → ZMod 2)) x ≠ 0 : Finset _) := by ext x; simp [K]
    rw [hset, Set.ncard_coe_finset]; omega
  have hK_ne : (K : Set (Fin m → ZMod 2)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hK_ncard]; have : 1 ≤ d' := Nat.one_le_two_pow; omega)
  have hK_dim : Module.finrank (ZMod 2) K.direction = m - (r - 1) := by
    have hpow := ncard_affineSubspace_eq_pow_finrank_direction hK_ne
    rw [hK_ncard] at hpow
    have hpow2 : 2 * d' = 2 ^ (m - (r - 1)) := by
      rw [show m - (r - 1) = (m - r) + 1 by omega, pow_succ']
    rw [hpow2] at hpow
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
  have hK_mem : rmIndicator (K : Set (Fin m → ZMod 2)) ∈ rmCode ((r - 1 : ℕ) : ℤ) m :=
    rmIndicator_mem_rmCode_of_finrank (by omega) hK_ne hK_dim
  have hK_diff_le : (Finset.univ.filter fun x ↦ x ∈ K ∧ g₁ x = 0).card ≤ k := by
    rw [← hMw_k]
    refine Finset.card_le_card_of_injOn (· + u) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ by
      have := congrArg (· + u) h; simpa [add_assoc, zmod2_vec_add_self] using this)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨⟨hxMu, hxMv⟩, hxg0⟩
    have hxu1 : g₁ (x + u) ≠ 0 := by
      have h1 := congrFun hMu_eq x
      rw [rmIndicator_of_mem hxMu, discreteDeriv_apply, hxg0, zero_add] at h1
      rw [h1]; decide
    have hxv1 : g₁ (x + v) ≠ 0 := by
      have h1 := congrFun hMv_eq x
      rw [rmIndicator_of_mem hxMv, discreteDeriv_apply, hxg0, zero_add] at h1
      rw [h1]; decide
    have hxw : x + u + w = x + v := by
      simp only [w]; ext j; simp only [Pi.add_apply]; have := zmod2_add_self; grind
    exact ⟨hxu1, hxw.symm ▸ hxv1⟩
  have hg₁K_le : hammingNorm (g₁ + rmIndicator (K : Set (Fin m → ZMod 2))) ≤ 3 * k := by
    have htri := hammingNorm_add_add_two_mul_card_support_inter g₁
      (rmIndicator (K : Set (Fin m → ZMod 2)))
    have hK_norm : hammingNorm (rmIndicator (K : Set (Fin m → ZMod 2))) = 2 * d' := by
      rw [hammingNorm_rmIndicator, hK_ncard]
    have hsplit_K : (Finset.univ.filter fun x ↦ g₁ x ≠ 0 ∧
          rmIndicator (K : Set (Fin m → ZMod 2)) x ≠ 0).card +
        (Finset.univ.filter fun x ↦ x ∈ K ∧ g₁ x = 0).card = 2 * d' := by
      rw [← hK_norm, hammingNorm]
      have h1 : (Finset.univ.filter fun x ↦ g₁ x ≠ 0 ∧
            rmIndicator (K : Set (Fin m → ZMod 2)) x ≠ 0) =
          (Finset.univ.filter fun x ↦ rmIndicator (K : Set (Fin m → ZMod 2)) x ≠ 0).filter
            (fun x ↦ g₁ x ≠ 0) := by ext x; simp [and_comm]
      have h2 : (Finset.univ.filter fun x ↦ x ∈ K ∧ g₁ x = 0) =
          (Finset.univ.filter fun x ↦ rmIndicator (K : Set (Fin m → ZMod 2)) x ≠ 0).filter
            (fun x ↦ ¬ g₁ x ≠ 0) := by ext x; simp [and_comm]
      rw [h1, h2, Finset.card_filter_add_card_filter_not]
    rw [hg₁_norm, hK_norm] at htri; omega
  let h' := g₀ + (g₁ + rmIndicator (K : Set (Fin m → ZMod 2)))
  have hh'_mem : h' ∈ rmCode ((r - 1 : ℕ) : ℤ) m := by
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    have heq : h' = (g₀ + g₁) + rmIndicator (K : Set (Fin m → ZMod 2)) := by simp [h', add_assoc]
    rw [heq]; exact Submodule.add_mem _ (hcast ▸ hsplit.2) hK_mem
  have hg₀_norm : hammingNorm g₀ = d' := by
    rw [hg₀, hammingNorm_rmIndicator, ncard_affineSubspace_eq_pow_finrank_direction hL₀, hdim₀]
  have hh'_lt : hammingNorm h' < 2 ^ (m - (r - 1)) := by
    have hle : hammingNorm h' ≤
        hammingNorm g₀ + hammingNorm (g₁ + rmIndicator (K : Set (Fin m → ZMod 2))) :=
      hammingNorm_add_le_add g₀ (g₁ + rmIndicator (K : Set (Fin m → ZMod 2)))
    have hpow : 2 ^ (m - (r - 1)) = 2 * d' := by
      rw [show m - (r - 1) = (m - r) + 1 by omega, pow_succ']
    rw [hpow]; omega
  have hh'_zero : h' = 0 := by
    by_contra hne
    have hge := le_hammingNorm_of_mem_rmCode (by omega) hh'_mem hne; omega
  have hg₀_eq : g₀ = g₁ + rmIndicator (K : Set (Fin m → ZMod 2)) := by
    ext x; exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hh'_zero x)
  rw [hg₀_eq] at hg₀_norm; omega

/-- **Small-weight classification for binary Reed–Muller codes with `m - r ≤ 4`**:
every nonzero codeword in $\mathcal{R}_2(r, m)$ of weight strictly less than
$\frac{7}{4} \cdot 2^{m - r}$ is either an $(m - r)$-flat indicator (weight $2^{m - r}$) or the
symmetric difference of two $(m - r)$-flats meeting in an $(m - r - 2)$-flat
(weight $\frac{3}{2} \cdot 2^{m - r}$). -/
theorem reedMuller_small_weight_le4 :
    ∀ {m r : ℕ}, r ≤ m → m - r ≤ 4 →
      ∀ {f : (Fin m → ZMod 2) → ZMod 2},
        f ∈ rmCode (r : ℤ) m → f ≠ 0 →
        4 * hammingNorm f < 7 * 2 ^ (m - r) →
        (hammingNorm f = 2 ^ (m - r) ∧
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
            Module.finrank (ZMod 2) L.direction = m - r ∧
            f = rmIndicator (L : Set (Fin m → ZMod 2))) ∨
        (2 ≤ m - r ∧ 2 ≤ r ∧ hammingNorm f = 3 * 2 ^ (m - r - 1) ∧
          ∃ L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L₁ : Set (Fin m → ZMod 2)).Nonempty ∧
            (L₂ : Set (Fin m → ZMod 2)).Nonempty ∧
            ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
              Set (Fin m → ZMod 2)).Nonempty ∧
            Module.finrank (ZMod 2) L₁.direction = m - r ∧
            Module.finrank (ZMod 2) L₂.direction = m - r ∧
            Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2 ∧
            f = rmIndicator (L₁ : Set _) + rmIndicator (L₂ : Set _))
  | m, r, hrm, hmr4, f, hf, hf0, hlt => by
    have hge := le_hammingNorm_of_mem_rmCode hrm hf hf0
    by_cases heq_min : hammingNorm f = 2 ^ (m - r)
    · exact Or.inl ⟨heq_min, (mem_rmCode_and_hammingNorm_eq_iff hrm f).mp ⟨hf, heq_min⟩⟩
    · have hgt : 2 ^ (m - r) < hammingNorm f := by omega
      have hgap := reedMuller_no_weight_between_d_and_three_halves_d hrm hf hgt
      have hr0 : r ≠ 0 := fun h ↦ by
        subst h; have := hammingNorm_le_two_pow f; simp at hgt; omega
      have hr1 : r ≠ 1 := fun h ↦ by
        subst h
        have h1 : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ rmCode 1 m := one_mem_rmCode (by omega) m
        by_cases hf1 : f = 1
        · subst hf1
          have hnorm : hammingNorm (1 : (Fin m → ZMod 2) → ZMod 2) = 2 ^ m := by
            have := hammingNorm_add_compl_one (1 : (Fin m → ZMod 2) → ZMod 2)
            have h0 : (1 : (Fin m → ZMod 2) → ZMod 2) + 1 = 0 := by ext x; exact zmod2_add_self 1
            rw [h0, hammingNorm_zero, add_zero] at this; exact this
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ']
          rw [hnorm, hpow] at hlt; omega
        · have hne : (1 : (Fin m → ZMod 2) → ZMod 2) + f ≠ 0 := fun h' ↦ hf1 <| by
            ext x; exact ((zmod2_add_eq_zero_iff 1 (f x)).mp (congrFun h' x)).symm
          have hge1 := le_hammingNorm_of_mem_rmCode hrm (Submodule.add_mem _ h1 hf) hne
          have hsum := hammingNorm_add_compl_one f
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ']
          rw [hpow] at hsum; omega
      have hmr0 : m - r ≠ 0 := fun h ↦ by rw [h, pow_zero] at hgt hlt; omega
      have heven : Even (hammingNorm f) := even_hammingNorm_of_mem_rmCode (by omega) hf
      have hmr1 : m - r ≠ 1 := fun h ↦ by
        rw [h, pow_one] at hgt hlt; rcases heven with ⟨t, ht⟩; omega
      have hr2 : 2 ≤ r := by omega
      have hmr2 : 2 ≤ m - r := by omega
      by_cases hmr_eq2 : m - r = 2
      · have hwt6 : hammingNorm f = 6 := by
          rw [hmr_eq2] at hgt hlt; rcases heven with ⟨t, ht⟩; omega
        have hr_eq : r = m - 2 := by omega
        subst hr_eq
        obtain ⟨L₁, L₂, h1, h2, h12, hd1, hd2, hd12, hsum⟩ :=
          reedMuller_weight_six_codim_two (by omega) hf hwt6
        exact Or.inr ⟨hmr2, hr2, by rw [hwt6, hmr_eq2]; norm_num, L₁, L₂, h1, h2, h12,
          by omega, by omega, by omega, hsum⟩
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hrm' : r ≤ m' := by omega
        have hmr'2 : 2 ≤ m' - r := by omega
        have h2le : 2 ≤ hammingNorm f := by
          have : 1 ≤ 2 ^ (m' + 1 - r) := Nat.one_le_two_pow; omega
        obtain ⟨A, t, hpos₀, hle₀₁⟩ := exists_agl_split_pos_le h2le
        let eAt := rmAffineEquiv A t
        let g : (Fin (m' + 1) → ZMod 2) → ZMod 2 := fun x ↦ f (x ᵥ* A.val + t)
        change 0 < hammingNorm (rmSplit₀ g) at hpos₀
        change hammingNorm (rmSplit₀ g) ≤ hammingNorm (rmSplit₁ g) at hle₀₁
        have hg_mem : g ∈ rmCode (r : ℤ) (m' + 1) := comp_affine_mem_rmCode A.val t hf
        have hg_norm : hammingNorm g = hammingNorm f := by
          have heq : g = fun x ↦ f (eAt.toEquiv x) := by ext x; simp [g, eAt, rmAffineEquiv_apply]
          rw [heq, hammingNorm_comp_equiv]
        have hsplit := (mem_rmCode_succ_iff (r : ℤ) g).mp hg_mem
        have hsum := hammingNorm_eq_add_split g
        have hpow : 2 ^ (m' + 1 - r) = 2 * 2 ^ (m' - r) := by
          rw [show m' + 1 - r = (m' - r) + 1 by omega, pow_succ']
        have hperiod : ∃ v : Fin (m' + 1) → ZMod 2, v ≠ 0 ∧ discreteDeriv v g = 0 := by
          have hg₀_lt : 4 * hammingNorm (rmSplit₀ g) < 7 * 2 ^ (m' - r) := by
            rw [hpow] at hlt; omega
          have hih0 := reedMuller_small_weight_le4 hrm' (by omega) hsplit.1
            (hammingNorm_pos_iff.mp hpos₀) hg₀_lt
          rcases hih0 with ⟨hg₀_eq, L₀, hL₀, hdim₀, hg₀_ind⟩ |
            ⟨_, _, hg₀_eq, L₁', L₂', _, _, hinter', _, _, hdim_int', hg₀_ind⟩
          · let k := hammingNorm (rmSplit₁ g) - 2 * 2 ^ (m' - r)
            have hk_eq : hammingNorm (rmSplit₁ g) = 2 * 2 ^ (m' - r) + k := by
              rw [hpow] at hgap; omega
            have hk_lt : 3 * k < 2 ^ (m' - r) := by
              have hcase : m' - r = 2 ∨ m' - r = 3 := by omega
              rcases hcase with h2 | h3
              · rw [h2] at hg₀_eq hk_eq ⊢
                rw [show m' + 1 - r = 3 by omega] at hgap hlt
                rcases heven with ⟨t', ht'⟩; omega
              · rw [h3] at hg₀_eq hk_eq ⊢
                rw [show m' + 1 - r = 4 by omega] at hgap hlt
                rcases heven with ⟨t', ht'⟩; omega
            obtain ⟨u, hu_mem, hu0, hdu⟩ :=
              exists_period_of_split_flat hrm' hr2 hmr'2 hk_lt hg_mem hL₀ hdim₀ hg₀_ind hk_eq
            refine ⟨Fin.cons 0 u, fun h ↦ hu0 (by ext j; simpa using congrFun h j.succ), ?_⟩
            ext x; rw [discreteDeriv_apply, Pi.zero_apply]
            rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
            · have hcons0 : (Fin.cons (0 : ZMod 2) (Fin.tail x) : Fin (m' + 1) → ZMod 2) = x := by
                rw [← hx0]; exact Fin.cons_self_tail x
              have hcons1 : x + Fin.cons (0 : ZMod 2) u = Fin.cons 0 (Fin.tail x + u) := by
                rw [← hcons0]; ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
              rw [hcons1, ← hcons0, Fin.tail_cons]
              have h0 := congrFun (discreteDeriv_rmIndicator_eq_zero hu_mem) (Fin.tail x)
              rw [← hg₀_ind, discreteDeriv_apply, rmSplit₀_apply, rmSplit₀_apply,
                Pi.zero_apply] at h0
              exact h0
            · have hcons1 : (Fin.cons (1 : ZMod 2) (Fin.tail x) : Fin (m' + 1) → ZMod 2) = x := by
                rw [← hx1]; exact Fin.cons_self_tail x
              have hcons2 : x + Fin.cons (0 : ZMod 2) u = Fin.cons 1 (Fin.tail x + u) := by
                rw [← hcons1]; ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
              rw [hcons2, ← hcons1, Fin.tail_cons]
              have h1 := congrFun hdu (Fin.tail x)
              rw [discreteDeriv_apply, rmSplit₁_apply, rmSplit₁_apply, Pi.zero_apply] at h1
              exact h1
          · by_cases hcase2 : m' - r = 2
            · have hw12 : hammingNorm g = 12 := by
                rw [show m' + 1 - r = 3 by omega] at hgap hlt
                rcases heven with ⟨t', ht'⟩; omega
              have h06 : hammingNorm (rmSplit₀ g) = 6 := by rw [hg₀_eq, hcase2]; norm_num
              have h16 : hammingNorm (rmSplit₁ g) = 6 := by omega
              exact exists_period_of_split_six_six hcase2 hr2 hg_mem h06 h16
            · have hcase3 : m' - r = 3 := by omega
              have hdim_pos : 0 < Module.finrank (ZMod 2) (L₁' ⊓ L₂').direction := by omega
              have hne_bot : (L₁' ⊓ L₂').direction ≠ ⊥ := fun hbot ↦ by
                rw [hbot, finrank_bot] at hdim_pos; omega
              obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
              have hu1 : u ∈ L₁'.direction := AffineSubspace.direction_le inf_le_left hu_mem
              have hu2 : u ∈ L₂'.direction := AffineSubspace.direction_le inf_le_right hu_mem
              let v : Fin (m' + 1) → ZMod 2 := Fin.cons 0 u
              have hv0 : v ≠ 0 := fun h ↦ hu0 (by ext j; simpa [v] using congrFun h j.succ)
              have hd_mem : discreteDeriv v g ∈ rmCode ((r - 1 : ℕ) : ℤ) (m' + 1) := by
                have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
                rw [hcast]; exact discreteDeriv_mem_rmCode v hg_mem
              have hd_s0 : rmSplit₀ (discreteDeriv v g) = 0 := by
                have h0 : discreteDeriv u (rmSplit₀ g) = 0 := by
                  rw [hg₀_ind, discreteDeriv_add, discreteDeriv_rmIndicator_eq_zero hu1,
                    discreteDeriv_rmIndicator_eq_zero hu2, add_zero]
                ext y
                have hcons : (Fin.cons (0 : ZMod 2) y : Fin (m' + 1) → ZMod 2) + v =
                    Fin.cons 0 (y + u) := by
                  ext j; refine Fin.cases (by simp [v]) (fun k ↦ by simp [v]) j
                simpa [rmSplit₀_apply, discreteDeriv_apply, hcons] using congrFun h0 y
              have hd_s1 : rmSplit₁ (discreteDeriv v g) = discreteDeriv u (rmSplit₁ g) := by
                ext y
                have hcons : (Fin.cons (1 : ZMod 2) y : Fin (m' + 1) → ZMod 2) + v =
                    Fin.cons 1 (y + u) := by
                  ext j; refine Fin.cases (by simp [v]) (fun k ↦ by simp [v]) j
                simp [rmSplit₁_apply, discreteDeriv_apply, hcons]
              have hd_lt : hammingNorm (discreteDeriv v g) < 2 ^ (m' + 1 - (r - 1)) := by
                have hle_d := hammingNorm_discreteDeriv_le u (rmSplit₁ g)
                rw [hammingNorm_eq_add_split, hd_s0, hammingNorm_zero, zero_add, hd_s1]
                rw [hcase3] at hg₀_eq
                rw [show m' + 1 - r = 4 by omega] at hlt
                rw [show m' + 1 - (r - 1) = 5 by omega]; omega
              have hd_zero : discreteDeriv v g = 0 := by
                by_contra hne
                have hge' := le_hammingNorm_of_mem_rmCode (by omega) hd_mem hne; omega
              exact ⟨v, hv0, hd_zero⟩
        obtain ⟨v, hv0, hdv⟩ := hperiod
        obtain ⟨B, q, hq_mem, hq_norm, hq_eq⟩ :=
          exists_quotient_of_discreteDeriv_eq_zero hv0 hg_mem hdv
        have hq0 : q ≠ 0 := fun h ↦ by
          rw [h, hammingNorm_zero, mul_zero] at hq_norm; omega
        have hq_lt : 4 * hammingNorm q < 7 * 2 ^ (m' - r) := by
          rw [hpow] at hlt; omega
        have hih := reedMuller_small_weight_le4 hrm' (by omega) hq_mem hq0 hq_lt
        rcases hih with ⟨hq_min, _⟩ |
          ⟨_, _, hq_wt, L₁', L₂', h1', h2', h12', hd1', hd2', hd12', hq_sum⟩
        · rw [hpow] at hgt; omega
        · obtain ⟨M₁, M₂, hM1, hM2, hM12, hMd1, hMd2, hMd12, hg_sum⟩ :=
            lift_two_flats_of_quotient hq_eq h1' h2' h12' hd1' hd2' hd12' hrm' hmr'2 hq_sum
          let L₁ := M₁.map eAt.toAffineMap
          let L₂ := M₂.map eAt.toAffineMap
          have hf_eq : f = fun x ↦ g (eAt.symm x) := by
            ext x
            have heq : g (eAt.symm x) = f (eAt (eAt.symm x)) := by
              rw [rmAffineEquiv_apply]
            rw [heq, eAt.apply_symm_apply]
          refine Or.inr ⟨hmr2, hr2, ?_, L₁, L₂, hM1.image _, hM2.image _, ?_, ?_, ?_, ?_, ?_⟩
          · have hpow3 : 2 ^ (m' + 1 - r - 1) = 2 * 2 ^ (m' - r - 1) := by
              rw [show m' + 1 - r - 1 = (m' - r - 1) + 1 by omega, pow_succ']
            rw [← hg_norm, hq_norm, hq_wt, hpow3]; ring
          · rw [← map_affineEquiv_inf]; exact hM12.image _
          · rw [finrank_direction_map_affineEquiv, hMd1]
          · rw [finrank_direction_map_affineEquiv, hMd2]
          · rw [← map_affineEquiv_inf, finrank_direction_map_affineEquiv, hMd12]
          · rw [hf_eq, hg_sum]
            ext x; simp only [Pi.add_apply]
            have h1 := congrFun (rmIndicator_comp_affineEquiv eAt.symm M₁) x
            have h2 := congrFun (rmIndicator_comp_affineEquiv eAt.symm M₂) x
            rw [h1, h2]; rfl

end Papers.arxiv_2603_25219

end
