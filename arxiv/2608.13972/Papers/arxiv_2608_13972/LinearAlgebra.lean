module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Algebra Preliminaries: Supermodularity, Complete Flags, and Apartments

Formalizes Lemmas 2.1 and 2.2 of Section 2.1 of Hiroshi Hirai, *Horospherically convex optimization
for fractional subspace packing and its applications* (`arXiv:2608.13972`, `main.tex:311-354`):

* **Lemma 2.1 (`lem:supermodular`)**: supermodularity of `X ↦ dim (S ∩ X)` and strict
  supermodularity of `X ↦ (dim X)^2` on incomparable subspaces.
* **Complete flags** (`CompleteFlag K n`) and chain extension to complete flags.
* **Lemma 2.2 (`lem:apartment`)**: existence of a common apartment basis for any two complete
  flags `X` and `Y` of `K^n` (with explicit permutation `σ : Equiv.Perm (Fin n)`).

The executable `O(n³)` adapted-basis algorithm (Lemma 2.3) lives in
`Papers.arxiv_2608_13972.AdaptedBasis`.

## Main definitions

* `Papers.arxiv_2608_13972.CompleteFlag`: complete flag of subspaces in `Fin n → K`.

## Main results

* `Papers.arxiv_2608_13972.finrank_inf_add_finrank_inf_le` (Lemma 2.1(1)).
* `Papers.arxiv_2608_13972.finrank_sq_add_finrank_sq_lt` (Lemma 2.1(2)).
* `Papers.arxiv_2608_13972.exists_common_apartment_basis_perm` and
  `Papers.arxiv_2608_13972.lemma_apartment` (Lemma 2.2).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset

/-! ### Lemma 2.1: Supermodularity of subspace dimensions -/

section Supermodular

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Lemma 2.1 (1)** (`lem:supermodular`, `main.tex:323`):
`dim (S ∩ X) + dim (S ∩ Y) ≤ dim (S ∩ (X ∩ Y)) + dim (S ∩ (X + Y))`. -/
theorem finrank_inf_add_finrank_inf_le (S X Y : Submodule K V) :
    Module.finrank K (S ⊓ X : Submodule K V) + Module.finrank K (S ⊓ Y : Submodule K V) ≤
      Module.finrank K (S ⊓ (X ⊓ Y) : Submodule K V) +
        Module.finrank K (S ⊓ (X ⊔ Y) : Submodule K V) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ X) (S ⊓ Y)
  have hinf : (S ⊓ X) ⊓ (S ⊓ Y) = S ⊓ (X ⊓ Y) := by
    ext v; simp [and_assoc, and_left_comm]
  have hsup_le : (S ⊓ X) ⊔ (S ⊓ Y) ≤ S ⊓ (X ⊔ Y) :=
    sup_le (inf_le_inf_left S le_sup_left) (inf_le_inf_left S le_sup_right)
  have hsup_dim : Module.finrank K ((S ⊓ X) ⊔ (S ⊓ Y) : Submodule K V) ≤
      Module.finrank K (S ⊓ (X ⊔ Y) : Submodule K V) :=
    Submodule.finrank_mono hsup_le
  rw [hinf] at hgrass
  omega

/-- **Lemma 2.1 (2)** (`lem:supermodular`, `main.tex:324`):
for incomparable subspaces `X, Y`, `(dim X)^2 + (dim Y)^2 < (dim (X ∩ Y))^2 + (dim (X + Y))^2`. -/
theorem finrank_sq_add_finrank_sq_lt {X Y : Submodule K V} (hXY : ¬ X ≤ Y) (hYX : ¬ Y ≤ X) :
    Module.finrank K X ^ 2 + Module.finrank K Y ^ 2 <
      Module.finrank K (X ⊓ Y : Submodule K V) ^ 2 +
        Module.finrank K (X ⊔ Y : Submodule K V) ^ 2 := by
  have hltX : (X ⊓ Y : Submodule K V) < X := lt_of_le_of_ne inf_le_left fun h =>
    hXY (h ▸ inf_le_right)
  have hltY : (X ⊓ Y : Submodule K V) < Y := lt_of_le_of_ne inf_le_right fun h =>
    hYX (h ▸ inf_le_left)
  have hdX : Module.finrank K (X ⊓ Y : Submodule K V) < Module.finrank K X :=
    Submodule.finrank_lt_finrank_of_lt hltX
  have hdY : Module.finrank K (X ⊓ Y : Submodule K V) < Module.finrank K Y :=
    Submodule.finrank_lt_finrank_of_lt hltY
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X Y
  set d := Module.finrank K (X ⊓ Y : Submodule K V)
  set a := Module.finrank K X - d
  set b := Module.finrank K Y - d
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hX : Module.finrank K X = d + a := by omega
  have hY : Module.finrank K Y = d + b := by omega
  have hS : Module.finrank K (X ⊔ Y : Submodule K V) = d + a + b := by omega
  rw [hX, hY, hS]
  nlinarith

end Supermodular

/-! ### Complete flags of `K^n` -/

/-- A complete flag `0 = X₀ < X₁ < ⋯ < Xₙ = Kⁿ` of vector subspaces in `Fin n → K`, where
`dim Xᵢ = i` for all `i : Fin (n + 1)` (`main.tex:338-342`). -/
@[ext]
structure CompleteFlag (K : Type*) [Field K] (n : ℕ) where
  /-- The `i`-dimensional subspace `Xᵢ` of the flag (`0 ≤ i ≤ n`). -/
  subspace : Fin (n + 1) → Submodule K (Fin n → K)
  /-- Monotonicity `Xᵢ ≤ Xⱼ` for `i ≤ j`. -/
  mono : Monotone subspace
  /-- Exact dimension `dim Xᵢ = i`. -/
  finrank_eq : ∀ i : Fin (n + 1), Module.finrank K (subspace i) = i.val

namespace CompleteFlag

section Basic

variable {K : Type*} [Field K] {n : ℕ}

/-- The 0-th subspace of a complete flag is `{0}`. -/
@[simp] theorem subspace_zero (X : CompleteFlag K n) : X.subspace 0 = ⊥ :=
  Submodule.finrank_eq_zero.mp (X.finrank_eq 0)

/-- The `n`-th subspace of a complete flag is `Kⁿ`. -/
@[simp] theorem subspace_last (X : CompleteFlag K n) : X.subspace (Fin.last n) = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((X.finrank_eq (Fin.last n)).trans (by simp))

/-- A complete flag is strictly increasing. -/
theorem strictMono (X : CompleteFlag K n) : StrictMono X.subspace := by
  intro i j hij
  exact lt_of_le_of_ne (X.mono hij.le) fun heq => by
    have h1 := X.finrank_eq i
    have h2 := X.finrank_eq j
    rw [heq] at h1
    exact (Nat.ne_of_lt hij) (h1.symm.trans h2)

/-- For any subspace `S`, `dim (S ∩ Xᵢ) - dim (S ∩ Xᵢ₋₁)` is `0` or `1`. -/
theorem finrank_inf_succ_le (X : CompleteFlag K n) (S : Submodule K (Fin n → K)) (i : Fin n) :
    Module.finrank K (S ⊓ X.subspace i.succ : Submodule K (Fin n → K)) ≤
      Module.finrank K (S ⊓ X.subspace i.castSucc : Submodule K (Fin n → K)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (S ⊓ X.subspace i.succ) (X.subspace i.castSucc)
  have hinf : (S ⊓ X.subspace i.succ) ⊓ X.subspace i.castSucc = S ⊓ X.subspace i.castSucc := by
    rw [inf_assoc, inf_eq_right.mpr (X.mono (Fin.castSucc_le_succ i))]
  have hsup_le : (S ⊓ X.subspace i.succ) ⊔ X.subspace i.castSucc ≤ X.subspace i.succ :=
    sup_le inf_le_right (X.mono (Fin.castSucc_le_succ i))
  have hsup_dim := Submodule.finrank_mono hsup_le
  rw [hinf, X.finrank_eq i.castSucc] at h1
  rw [X.finrank_eq i.succ] at hsup_dim
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 hsup_dim
  omega

/-- Monotonicity of `dim (S ∩ Xᵢ)` along a complete flag. -/
theorem finrank_inf_mono (X : CompleteFlag K n) (S : Submodule K (Fin n → K)) :
    Monotone fun i : Fin (n + 1) =>
      Module.finrank K (S ⊓ X.subspace i : Submodule K (Fin n → K)) :=
  fun _ _ hij => Submodule.finrank_mono (inf_le_inf_left S (X.mono hij))

/-- The complete flag generated by an ordered basis `b` of `Kⁿ` (`Module.Basis.flag`). -/
noncomputable def ofBasis (b : Module.Basis (Fin n) K (Fin n → K)) : CompleteFlag K n where
  subspace := b.flag
  mono := b.flag_mono
  finrank_eq i := by
    rw [Module.Basis.flag]
    have hli : LinearIndependent K (fun j : {j : Fin n // j.castSucc < i} => b j.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : {j : Fin n // j.castSucc < i} => b j.1) =
        b '' {j : Fin n | j.castSucc < i} := by
      ext x; simp
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_subtype]
    have hbi : Finset.filter (fun j : Fin n => j.castSucc < i) Finset.univ =
        Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      ext j; simp [Fin.lt_def]
    rw [hbi]
    have hmap : (Finset.univ.filter fun j : Fin n => j.val < i.val).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmlt : m < i.val := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp [hmlt], rfl⟩
    rw [hmap, Finset.card_range]

@[simp] theorem ofBasis_subspace (b : Module.Basis (Fin n) K (Fin n → K)) (i : Fin (n + 1)) :
    (ofBasis b).subspace i = b.flag i := by rfl

end Basic

/-- The standard complete flag of `Kⁿ` generated by the standard basis `Pi.basisFun K (Fin n)`. -/
noncomputable def standard (K : Type*) [Field K] (n : ℕ) : CompleteFlag K n :=
  ofBasis (Pi.basisFun K (Fin n))

section Operations

variable {K : Type*} [Field K] {n : ℕ}

noncomputable instance : Inhabited (CompleteFlag K n) := ⟨standard K n⟩

/-- Every complete flag is realized by some ordered basis of `Kⁿ`. -/
theorem exists_basis (X : CompleteFlag K n) :
    ∃ b : Module.Basis (Fin n) K (Fin n → K), ofBasis b = X := by
  have hv : ∀ i : Fin n, ∃ v : Fin n → K, v ∈ X.subspace i.succ ∧ v ∉ X.subspace i.castSucc := by
    intro i
    exact IsConcreteLE.exists_of_lt (X.strictMono (@Fin.castSucc_lt_succ n i))
  choose v hv_mem hv_notMem using hv
  have hspan : ∀ k : Fin (n + 1),
      Submodule.span K (v '' {j : Fin n | j.castSucc < k}) = X.subspace k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      simp only [subspace_zero]
      have hemp : {j : Fin n | j.castSucc < 0} = ∅ := by
        ext j; simp
      rw [hemp]; simp
    | succ i ih =>
      have hset : v '' {j : Fin n | j.castSucc < i.succ} =
          insert (v i) (v '' {j : Fin n | j.castSucc < i.castSucc}) := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hj) with hlt | heq
          · exact Or.inr ⟨j, hlt, rfl⟩
          · have hji : j = i := Fin.castSucc_injective n heq
            subst hji
            exact Or.inl rfl
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨i, @Fin.castSucc_lt_succ n i, rfl⟩
          · exact ⟨j, lt_trans hj (@Fin.castSucc_lt_succ n i), rfl⟩
      rw [hset, Submodule.span_insert, ih]
      have hle : (K ∙ v i) ⊔ X.subspace i.castSucc ≤ X.subspace i.succ :=
        sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv_mem i))
          (X.mono (Fin.castSucc_le_succ i))
      have hlt : X.subspace i.castSucc < (K ∙ v i) ⊔ X.subspace i.castSucc := by
        refine lt_of_le_of_ne le_sup_right fun heq => hv_notMem i ?_
        rw [heq]
        exact mem_sup_left (Submodule.mem_span_singleton_self (v i))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_le := Submodule.finrank_mono hle
      rw [X.finrank_eq i.castSucc] at hdim_lt
      rw [X.finrank_eq i.succ] at hdim_le
      simp only [Fin.val_castSucc, Fin.val_succ] at hdim_lt hdim_le
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [X.finrank_eq i.succ]; simp; omega)
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    have h := hspan (Fin.last n)
    rw [subspace_last] at h
    have hset : v '' {j : Fin n | j.castSucc < Fin.last n} = Set.range v := by
      ext x; simp [Fin.castSucc_lt_last]
    rwa [hset] at h
  have hli : LinearIndependent K v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
  refine ⟨Module.Basis.mk hli htop.ge, ?_⟩
  ext k x
  change x ∈ (Module.Basis.mk hli htop.ge).flag k ↔ x ∈ X.subspace k
  rw [Module.Basis.flag, Module.Basis.coe_mk, hspan k]

/-- Extend any finite chain of subspaces of `Kⁿ` to a complete flag containing every subspace
in the chain at its exact dimension. -/
theorem exists_of_chain (C : Finset (Submodule K (Fin n → K)))
    (hC : IsChain (· ≤ ·) (C : Set (Submodule K (Fin n → K)))) :
    ∃ X : CompleteFlag K n, ∀ W ∈ C,
      ∃ i : Fin (n + 1), X.subspace i = W := by
  classical
  -- Prove by strong induction on `n + 1 - C.card` that any chain can be refined until all
  -- dimensions `0, …, n` appear.
  suffices h : ∀ k (S : Finset (Submodule K (Fin n → K))),
      IsChain (· ≤ ·) (S : Set (Submodule K (Fin n → K))) →
      n + 1 - S.card ≤ k →
      ∃ X : CompleteFlag K n, ∀ W ∈ S, ∃ i : Fin (n + 1), X.subspace i = W by
    exact h (n + 1) C hC (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro S hS hcard
    have hinj : Set.InjOn (fun W : Submodule K (Fin n → K) => Module.finrank K W) (S : Set _) := by
      intro U hU V hV hdim
      rcases hS.total hU hV with hle | hle
      · exact Submodule.eq_of_le_of_finrank_eq hle hdim
      · exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm
    have hmaps : Set.MapsTo (fun W : Submodule K (Fin n → K) =>
        (⟨Module.finrank K W,
          Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ :
          Fin (n + 1))) (S : Set _) (Finset.univ : Finset (Fin (n + 1))) :=
      fun _ _ => Finset.mem_univ _
    have hcard_le : S.card ≤ n + 1 := by
      have h1 := Finset.card_le_card_of_injOn
        (f := fun W : Submodule K (Fin n → K) =>
          (⟨Module.finrank K W,
            Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ :
            Fin (n + 1)))
        (fun W _ => Finset.mem_univ _)
        (fun U hU V hV heq => hinj hU hV (congrArg Fin.val heq))
      simpa using h1
    have hcard_eq : S.card = n + 1 := by omega
    -- Hence `W ↦ ⟨finrank W, _⟩` is a bijection `S → Fin (n + 1)`.
    have hsurj : ∀ i : Fin (n + 1), ∃ W ∈ S, Module.finrank K W = i.val := by
      intro i
      have hbij : Finset.image (fun W : Submodule K (Fin n → K) =>
          (⟨Module.finrank K W,
            Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ :
            Fin (n + 1))) S = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn (fun U hU V hV heq => hinj hU hV (congrArg Fin.val heq)),
          hcard_eq, Fintype.card_fin]
      have hi : i ∈ Finset.image (fun W : Submodule K (Fin n → K) =>
          (⟨Module.finrank K W,
            Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ :
            Fin (n + 1))) S := hbij ▸ Finset.mem_univ i
      obtain ⟨W, hWS, hWi⟩ := Finset.mem_image.mp hi
      exact ⟨W, hWS, congrArg Fin.val hWi⟩
    choose f hfS hfdim using hsurj
    refine ⟨⟨f, ?_, hfdim⟩, ?_⟩
    · intro i j hij
      rcases hS.total (hfS i) (hfS j) with hle | hle
      · exact hle
      · have hdim : Module.finrank K (f j) ≤ Module.finrank K (f i) := Submodule.finrank_mono hle
        rw [hfdim i, hfdim j] at hdim
        have hij' : i.val ≤ j.val := hij
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfdim i, hfdim j]; omega)).ge
    · intro W hWS
      let idx : Fin (n + 1) := ⟨Module.finrank K W,
        Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩
      exact ⟨idx, hinj (hfS idx) hWS (hfdim idx)⟩
  | succ k ih =>
    intro S hS hcard
    by_cases hfull : n + 1 ≤ S.card
    · exact ih S hS (by omega)
    · -- Either `⊥ ∉ S`, `⊤ ∉ S`, or there is a missing dimension `d` between two elements.
      by_cases hbot : (⊥ : Submodule K (Fin n → K)) ∉ S
      · have hS' : IsChain (· ≤ ·)
            ((insert (⊥ : Submodule K (Fin n → K)) S : Finset (Submodule K (Fin n → K))) :
              Set (Submodule K (Fin n → K))) := by
          intro U hU V hV hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hU hV
          rcases hU with rfl | hU <;> rcases hV with rfl | hV
          · exact (hne rfl).elim
          · exact Or.inl bot_le
          · exact Or.inr bot_le
          · exact hS hU hV hne
        obtain ⟨X, hX⟩ := ih (insert ⊥ S) hS' (by rw [Finset.card_insert_of_notMem hbot]; omega)
        exact ⟨X, fun W hW => hX W (Finset.mem_insert_of_mem hW)⟩
      · push Not at hbot
        by_cases htop : (⊤ : Submodule K (Fin n → K)) ∉ S
        · have hS' : IsChain (· ≤ ·)
              ((insert (⊤ : Submodule K (Fin n → K)) S : Finset (Submodule K (Fin n → K))) :
                Set (Submodule K (Fin n → K))) := by
            intro U hU V hV hne
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hU hV
            rcases hU with rfl | hU <;> rcases hV with rfl | hV
            · exact (hne rfl).elim
            · exact Or.inr le_top
            · exact Or.inl le_top
            · exact hS hU hV hne
          obtain ⟨X, hX⟩ := ih (insert ⊤ S) hS' (by rw [Finset.card_insert_of_notMem htop]; omega)
          exact ⟨X, fun W hW => hX W (Finset.mem_insert_of_mem hW)⟩
        · push Not at htop
          -- Find a missing dimension `d ∈ {0, …, n}` not achieved by any element of `S`.
          have hex_miss : ∃ d : Fin (n + 1), ∀ W ∈ S, Module.finrank K W ≠ d.val := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ : Finset (Fin (n + 1))) ⊆
                S.image (fun W : Submodule K (Fin n → K) =>
                  (⟨Module.finrank K W,
                    Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ :
                    Fin (n + 1))) := by
              intro d _
              obtain ⟨W, hWS, hWd⟩ := hall d
              exact Finset.mem_image.mpr ⟨W, hWS, Fin.ext hWd⟩
            have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            omega
          obtain ⟨d, hd_miss⟩ := hex_miss
          -- Let `U ∈ S` have maximum dimension `< d`, and `V ∈ S` have minimum dimension `> d`.
          let below : Finset (Submodule K (Fin n → K)) :=
            S.filter fun W : Submodule K (Fin n → K) => Module.finrank K W < d.val
          let above : Finset (Submodule K (Fin n → K)) :=
            S.filter fun W : Submodule K (Fin n → K) => d.val < Module.finrank K W
          have hbelow_ne : below.Nonempty := by
            refine ⟨⊥, Finset.mem_filter.mpr ⟨hbot, ?_⟩⟩
            have hd0 : d.val ≠ 0 := fun h0 => hd_miss ⊥ hbot (by simp [h0])
            simp only [finrank_bot]
            omega
          have habove_ne : above.Nonempty := by
            refine ⟨⊤, Finset.mem_filter.mpr ⟨htop, ?_⟩⟩
            have hdn : d.val ≠ n := fun hn => hd_miss ⊤ htop (by simp [hn])
            have htopdim : Module.finrank K (⊤ : Submodule K (Fin n → K)) = n := by
              simp
            omega
          obtain ⟨U, hU_mem, hU_max⟩ :=
            below.exists_max_image (fun W : Submodule K (Fin n → K) => Module.finrank K W) hbelow_ne
          obtain ⟨V, hV_mem, hV_min⟩ :=
            above.exists_min_image (fun W : Submodule K (Fin n → K) => Module.finrank K W) habove_ne
          have hUS : U ∈ S := (Finset.mem_filter.mp hU_mem).1
          have hU_lt : Module.finrank K U < d.val := (Finset.mem_filter.mp hU_mem).2
          have hVS : V ∈ S := (Finset.mem_filter.mp hV_mem).1
          have hV_gt : d.val < Module.finrank K V := (Finset.mem_filter.mp hV_mem).2
          have hUV : U < V := by
            rcases hS.total hUS hVS with hle | hle
            · exact lt_of_le_of_ne hle fun heq => by rw [heq] at hU_lt; omega
            · exfalso
              have := Submodule.finrank_mono hle
              omega
          obtain ⟨v, hvV, hvU⟩ := IsConcreteLE.exists_of_lt hUV
          let W₀ : Submodule K (Fin n → K) := U ⊔ (K ∙ v)
          have hUW₀ : U < W₀ := lt_of_le_of_ne le_sup_left fun heq => hvU <| by
            rw [heq]; exact mem_sup_right (Submodule.mem_span_singleton_self v)
          have hW₀V : W₀ ≤ V := sup_le hUV.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
          have hW₀_dim : Module.finrank K W₀ = Module.finrank K U + 1 := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
            have hinf : U ⊓ (K ∙ v) = ⊥ := by
              rw [eq_bot_iff]
              intro x ⟨hxU, hxspan⟩
              rw [SetLike.mem_coe] at hxU hxspan
              rw [Submodule.mem_span_singleton] at hxspan
              obtain ⟨c, rfl⟩ := hxspan
              by_cases hc : c = 0
              · simp [hc]
              · exfalso; apply hvU
                have := U.smul_mem c⁻¹ hxU
                rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            have hv0 : v ≠ 0 := fun h0 => hvU (h0 ▸ U.zero_mem)
            rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at h1
            exact h1
          have hW₀_notMem : W₀ ∉ S := by
            intro hmem
            have hne := hd_miss W₀ hmem
            by_cases hlt : Module.finrank K W₀ < d.val
            · have := hU_max W₀ (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
              omega
            · have hgt : d.val < Module.finrank K W₀ := by omega
              have := hV_min W₀ (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
              omega
          have hS' : IsChain (· ≤ ·)
              ((insert W₀ S : Finset (Submodule K (Fin n → K))) :
                Set (Submodule K (Fin n → K))) := by
            intro A hA B hB hne
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hA hB
            have hcomp : ∀ Z ∈ S, Z ≤ W₀ ∨ W₀ ≤ Z := by
              intro Z hZS
              have hZne := hd_miss Z hZS
              by_cases hZlt : Module.finrank K Z < d.val
              · have hZU_dim := hU_max Z (Finset.mem_filter.mpr ⟨hZS, hZlt⟩)
                rcases hS.total hZS hUS with hle | hle
                · exact Or.inl (hle.trans hUW₀.le)
                · exact Or.inl ((Submodule.eq_of_le_of_finrank_eq hle
                    (le_antisymm (Submodule.finrank_mono hle) hZU_dim)).symm.le.trans hUW₀.le)
              · have hZgt : d.val < Module.finrank K Z := by omega
                have hVZ_dim := hV_min Z (Finset.mem_filter.mpr ⟨hZS, hZgt⟩)
                rcases hS.total hVS hZS with hle | hle
                · exact Or.inr (hW₀V.trans hle)
                · exact Or.inr (hW₀V.trans (Submodule.eq_of_le_of_finrank_eq hle
                    (le_antisymm (Submodule.finrank_mono hle) hVZ_dim)).symm.le)
            rcases hA with rfl | hA <;> rcases hB with rfl | hB
            · exact (hne rfl).elim
            · exact (hcomp B hB).symm
            · exact hcomp A hA
            · exact hS hA hB hne
          obtain ⟨X, hX⟩ := ih (insert W₀ S) hS'
            (by rw [Finset.card_insert_of_notMem hW₀_notMem]; omega)
          exact ⟨X, fun W hW => hX W (Finset.mem_insert_of_mem hW)⟩

/-- Extend any single subspace `W` of `Kⁿ` to a complete flag containing `W`. -/
theorem exists_containing_subspace (W : Submodule K (Fin n → K)) :
    ∃ X : CompleteFlag K n,
      X.subspace ⟨Module.finrank K W,
        Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le W)⟩ = W := by
  obtain ⟨X, hX⟩ := exists_of_chain ({W} : Finset _) (by simp)
  obtain ⟨i, hi⟩ := hX W (Finset.mem_singleton_self W)
  have hval : i.val = Module.finrank K W := by rw [← X.finrank_eq i, hi]
  refine ⟨X, ?_⟩
  convert hi using 2
  exact Fin.ext hval.symm

end Operations

end CompleteFlag

/-! ### Lemma 2.2: Common apartment basis for two complete flags -/

section Apartment

variable {K : Type*} [Field K] {n : ℕ}

/-- **Strengthened Lemma 2.2** (`lem:apartment`, `main.tex:345-350`):
for any two complete flags `X, Y` of `Kⁿ`, there exist a basis `b` of `Kⁿ` and a permutation
`σ : Equiv.Perm (Fin n)` such that `Xᵢ = span {b r | r < i}` and `Yⱼ = span {b r | σ r < j}`
for all `i, j : Fin (n + 1)`. -/
theorem exists_common_apartment_basis_perm (X Y : CompleteFlag K n) :
    ∃ (b : Module.Basis (Fin n) K (Fin n → K)) (σ : Equiv.Perm (Fin n)),
      CompleteFlag.ofBasis b = X ∧
      ∀ j : Fin (n + 1),
        Y.subspace j = Submodule.span K (b '' {r : Fin n | (σ r).castSucc < j}) := by
  classical
  -- For each `i : Fin n`, let `σ(i)` be the least `j : Fin n` with `X_{i+1} ∩ Y_{j+1} ≰ X_i`.
  have hex_j : ∀ i : Fin n, ∃ j : Fin n,
      ¬ (X.subspace i.succ ⊓ Y.subspace j.succ ≤ X.subspace i.castSucc) := by
    intro i
    have hex : ∃ k : Fin (n + 1), ¬ (X.subspace i.succ ⊓ Y.subspace k ≤ X.subspace i.castSucc) := by
      refine ⟨Fin.last n, ?_⟩
      rw [Y.subspace_last, inf_top_eq]
      exact not_le_of_gt (X.strictMono (@Fin.castSucc_lt_succ n i))
    obtain ⟨k, hk⟩ := hex
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, Y.subspace_zero, inf_bot_eq] at hk; exact hk bot_le
    refine ⟨k.pred hk0, ?_⟩
    simpa [Fin.succ_pred] using hk
  let filt : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j : Fin n =>
      ¬ (X.subspace i.succ ⊓ Y.subspace j.succ ≤ X.subspace i.castSucc)
  have hfilt_ne : ∀ i : Fin n, (filt i).Nonempty := fun i => by
    obtain ⟨j, hj⟩ := hex_j i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let σFun : Fin n → Fin n := fun i => (filt i).min' (hfilt_ne i)
  have hσ_not_le : ∀ i : Fin n,
      ¬ (X.subspace i.succ ⊓ Y.subspace (σFun i).succ ≤ X.subspace i.castSucc) := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem (filt i) (hfilt_ne i))).2
  have hσ_min : ∀ i : Fin n,
      X.subspace i.succ ⊓ Y.subspace (σFun i).castSucc ≤ X.subspace i.castSucc := by
    intro i
    by_cases h0 : (σFun i).val = 0
    · have hcs : (σFun i).castSucc = 0 := Fin.ext h0
      rw [hcs]; simp
    · let j' : Fin n := ⟨(σFun i).val - 1, by omega⟩
      have hj'_lt : j' < σFun i := Fin.lt_def.mpr (by simp [j']; omega)
      have hj'_eq : j'.succ = (σFun i).castSucc := Fin.ext (by simp [j']; omega)
      rw [← hj'_eq]
      by_contra hnot
      have hle := Finset.min'_le (filt i) j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact (not_le_of_gt hj'_lt) hle
  -- Choose `v i ∈ (X_{i+1} ∩ Y_{σ(i)+1}) \ X_i`.
  have hv_ex : ∀ i : Fin n, ∃ v : Fin n → K,
      v ∈ X.subspace i.succ ∧ v ∈ Y.subspace (σFun i).succ ∧ v ∉ X.subspace i.castSucc := by
    intro i
    have hnot := hσ_not_le i
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨v, ⟨hvX, hvY⟩, hvnot⟩ := hnot
    exact ⟨v, hvX, hvY, hvnot⟩
  choose v hvX hvY hv_notX using hv_ex
  have hv_notY : ∀ i : Fin n, v i ∉ Y.subspace (σFun i).castSucc := by
    intro i hmem
    exact hv_notX i (hσ_min i ⟨hvX i, hmem⟩)
  -- Prove `σFun` is injective.
  have hσ_lt_absurd : ∀ i₁ i₂ : Fin n, σFun i₁ = σFun i₂ → i₁ < i₂ → False := by
    intro i₁ i₂ heq hlt
    -- Both `v i₁` and `v i₂` lie in `Y_{j+1} \ Y_j` where `j = σFun i₂`.
    have hv1Y : v i₁ ∈ Y.subspace (σFun i₂).succ := heq ▸ hvY i₁
    have hv1_notY : v i₁ ∉ Y.subspace (σFun i₂).castSucc := heq ▸ hv_notY i₁
    have hsup : (K ∙ v i₁) ⊔ Y.subspace (σFun i₂).castSucc = Y.subspace (σFun i₂).succ := by
      have hle : (K ∙ v i₁) ⊔ Y.subspace (σFun i₂).castSucc ≤ Y.subspace (σFun i₂).succ :=
        sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv1Y)
          (Y.mono (Fin.castSucc_le_succ _))
      have hlt' : Y.subspace (σFun i₂).castSucc <
          (K ∙ v i₁) ⊔ Y.subspace (σFun i₂).castSucc :=
        lt_of_le_of_ne le_sup_right fun h => hv1_notY (h ▸ mem_sup_left (mem_span_singleton_self _))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt'
      have hdim_le := Submodule.finrank_mono hle
      rw [Y.finrank_eq (σFun i₂).castSucc] at hdim_lt
      rw [Y.finrank_eq (σFun i₂).succ] at hdim_le
      simp only [Fin.val_castSucc, Fin.val_succ] at hdim_lt hdim_le
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [Y.finrank_eq (σFun i₂).succ]; simp; omega)
    have hv2_mem : v i₂ ∈ (K ∙ v i₁) ⊔ Y.subspace (σFun i₂).castSucc := hsup ▸ hvY i₂
    rw [Submodule.mem_sup] at hv2_mem
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := hv2_mem
    rw [Submodule.mem_span_singleton] at hw₁
    obtain ⟨c, rfl⟩ := hw₁
    have hv1_in_Xi2 : v i₁ ∈ X.subspace i₂.castSucc :=
      X.mono (Fin.succ_le_castSucc_iff.mpr hlt) (hvX i₁)
    have hw2_in_Xi2succ : w₂ ∈ X.subspace i₂.succ := by
      have h1 : w₂ = v i₂ - c • v i₁ := by rw [← hw_eq]; abel
      rw [h1]
      exact (X.subspace i₂.succ).sub_mem (hvX i₂)
        ((X.subspace i₂.succ).smul_mem c (X.mono (Fin.castSucc_le_succ i₂) hv1_in_Xi2))
    have hw2_in_Xi2 : w₂ ∈ X.subspace i₂.castSucc := hσ_min i₂ ⟨hw2_in_Xi2succ, hw₂⟩
    have hv2_in_Xi2 : v i₂ ∈ X.subspace i₂.castSucc := by
      rw [← hw_eq]
      exact (X.subspace i₂.castSucc).add_mem ((X.subspace i₂.castSucc).smul_mem c hv1_in_Xi2)
        hw2_in_Xi2
    exact hv_notX i₂ hv2_in_Xi2
  have hσ_inj : Function.Injective σFun := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hσ_lt_absurd i₁ i₂ heq hlt
    · exact hσ_lt_absurd i₂ i₁ heq.symm hgt
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  -- Show `v` generates `X` and hence is a basis.
  have hspanX : ∀ k : Fin (n + 1),
      Submodule.span K (v '' {r : Fin n | r.castSucc < k}) = X.subspace k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      simp only [CompleteFlag.subspace_zero]
      have hemp : {r : Fin n | r.castSucc < 0} = ∅ := by ext r; simp
      rw [hemp]; simp
    | succ i ih =>
      have hset : v '' {r : Fin n | r.castSucc < i.succ} =
          insert (v i) (v '' {r : Fin n | r.castSucc < i.castSucc}) := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨r, hr, rfl⟩
          rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hr) with hlt | heq
          · exact Or.inr ⟨r, hlt, rfl⟩
          · have hri : r = i := Fin.castSucc_injective n heq
            subst hri
            exact Or.inl rfl
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · exact ⟨i, @Fin.castSucc_lt_succ n i, rfl⟩
          · exact ⟨r, lt_trans hr (@Fin.castSucc_lt_succ n i), rfl⟩
      rw [hset, Submodule.span_insert, ih]
      have hle : (K ∙ v i) ⊔ X.subspace i.castSucc ≤ X.subspace i.succ :=
        sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hvX i))
          (X.mono (Fin.castSucc_le_succ i))
      have hlt' : X.subspace i.castSucc < (K ∙ v i) ⊔ X.subspace i.castSucc :=
        lt_of_le_of_ne le_sup_right fun h =>
          hv_notX i (h ▸ mem_sup_left (mem_span_singleton_self _))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt'
      have hdim_le := Submodule.finrank_mono hle
      rw [X.finrank_eq i.castSucc] at hdim_lt
      rw [X.finrank_eq i.succ] at hdim_le
      simp only [Fin.val_castSucc, Fin.val_succ] at hdim_lt hdim_le
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [X.finrank_eq i.succ]; simp; omega)
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    have h := hspanX (Fin.last n)
    rw [X.subspace_last] at h
    have hset : v '' {r : Fin n | r.castSucc < Fin.last n} = Set.range v := by
      ext x; simp [Fin.castSucc_lt_last]
    rwa [hset] at h
  have hli : LinearIndependent K v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
  let b : Module.Basis (Fin n) K (Fin n → K) := Module.Basis.mk hli htop.ge
  refine ⟨b, σ, ?_, ?_⟩
  · ext k x
    change x ∈ b.flag k ↔ x ∈ X.subspace k
    rw [Module.Basis.flag, Module.Basis.coe_mk, hspanX k]
  · intro j
    have hsub : Submodule.span K (b '' {r : Fin n | (σ r).castSucc < j}) ≤ Y.subspace j := by
      rw [Submodule.span_le]
      rintro x ⟨r, hr, rfl⟩
      rw [Module.Basis.coe_mk]
      have hle : (σFun r).succ ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt hr)
      exact Y.mono hle (hvY r)
    have hdim : Module.finrank K
        (Submodule.span K (b '' {r : Fin n | (σ r).castSucc < j})) = j.val := by
      have hli' : LinearIndependent K (fun r : {r : Fin n // (σ r).castSucc < j} => b r.1) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      have hrange : Set.range (fun r : {r : Fin n // (σ r).castSucc < j} => b r.1) =
          b '' {r : Fin n | (σ r).castSucc < j} := by ext x; simp
      rw [← hrange, finrank_span_eq_card hli', Fintype.card_subtype]
      have hmap : (Finset.univ.filter fun r : Fin n => (σ r).castSucc < j).card =
          (Finset.range j.val).card := by
        refine Finset.card_bij (fun r _ => (σ r).val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc] at hr
          exact Finset.mem_range.mpr hr
        · intro r₁ _ r₂ _ h
          exact σ.injective (Fin.ext h)
        · intro m hm
          have hmlt : m < j.val := Finset.mem_range.mp hm
          refine ⟨σ.symm ⟨m, by omega⟩, ?_, by simp⟩
          simp [Fin.lt_def, hmlt]
      rw [hmap, Finset.card_range]
    exact (Submodule.eq_of_le_of_finrank_eq hsub (hdim.trans (Y.finrank_eq j).symm)).symm

/-- **Lemma 2.2** (`lem:apartment`, `main.tex:345-350`):
for any two complete flags `X, Y` of `Kⁿ`, there exists a basis `v₁, …, vₙ` of `Kⁿ` such that
every subspace in `X ∪ Y` is spanned by a subset of `{v₁, …, vₙ}`. -/
theorem lemma_apartment (X Y : CompleteFlag K n) :
    ∃ b : Module.Basis (Fin n) K (Fin n → K),
      ∀ W : Submodule K (Fin n → K),
        ((∃ i, X.subspace i = W) ∨ (∃ j, Y.subspace j = W)) →
        ∃ I : Finset (Fin n), W = Submodule.span K (b '' (I : Set (Fin n))) := by
  classical
  obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm X Y
  refine ⟨b, fun W hW => ?_⟩
  rcases hW with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨Finset.univ.filter fun r : Fin n => r.castSucc < i, ?_⟩
    rw [← hX, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
    simp [Finset.coe_filter]
  · refine ⟨Finset.univ.filter fun r : Fin n => (σ r).castSucc < j, ?_⟩
    rw [hY j]
    simp [Finset.coe_filter]

end Apartment

end Papers.arxiv_2608_13972
