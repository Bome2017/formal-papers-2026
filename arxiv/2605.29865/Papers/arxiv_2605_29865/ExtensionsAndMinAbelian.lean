module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.Defs

/-!
# Extensions, Direct Products, and Minimal Condition on Abelian Ideals

This module formalizes the extension theorems, direct-product closure, and equivalence between
Artinian and quasi-Artinian left Leibniz algebras from Sections 3 and 4 of Tcheka, Biyogmam,
Bogmis, and Mbatchou, *Descending Chain Conditions on Leibniz Algebras* (`arXiv:2605.29865`):

- **Theorem 3.9(1) & (2)** (`isQuasiArtinian_of_quotient_and_artinian_ideal`,
  `isQuasiArtinian_of_quasiArtinian_ideal_and_solvable_quotient`): extensions of Artinian ideals
  by quasi-Artinian quotients, and extensions of quasi-Artinian ideals by solvable quotients, are
  quasi-Artinian.
- **Corollary 3.10(1) & (2)** (`isQuasiArtinian_of_simple_ideal_and_solvable_quotient`,
  `isQuasiArtinian_of_simple_ideal_and_abelian_quotient`, and the ideal-simple variants
  `isQuasiArtinian_of_idealSimple_and_solvable_quotient`,
  `isQuasiArtinian_of_idealSimple_and_abelian_quotient`): extensions of general Leibniz-simple
  (`IsSimpleLeibniz`, 3-ideal lattice) ideals or ideal-simple (`IsSimple`) ideals by solvable or
  abelian quotients are quasi-Artinian.
- **Proposition 3.13** (`isQuasiArtinian_prod`, `isQuasiArtinian_pi`): binary and finite indexed
  direct products of quasi-Artinian left Leibniz algebras are quasi-Artinian.
- **Proposition 4.1 (inclusion)** (`isQuotMinSolvable_of_isArtinianLeibniz`): every Artinian left
  Leibniz algebra has all quotients satisfying the minimal condition on solvable two-sided ideals.
- **Lemma 4.2** (`quotMinSolvable_iff_quotMinAbelian`):
  `(min-◁_{E U})^Q = (min-◁ U)^Q`.
- **Theorem 4.3** (`isArtinianLeibniz_iff_quotMinAbelian_and_isQuasiArtinian`):
  `min-◁ = (min-◁ U)^Q ∩ q min-◁`.
- **Corollary 4.4** (`isArtinianLeibniz_of_isQuasiArtinian_of_quot_mem`,
  `isArtinianLeibniz_of_isQuasiArtinian_of_isQClosed`): for any `Q`-closed class `X ⊆ min-◁ U`,
  `q min-◁ ∩ X ⊆ min-◁`.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u v w

section ProdInstances

/-- Componentwise bracket on the binary product of two left Leibniz algebras. -/
scoped instance instBracketProd {L₁ : Type v} {L₂ : Type w}
    [Bracket L₁ L₁] [Bracket L₂ L₂] : Bracket (L₁ × L₂) (L₁ × L₂) where
  bracket x y := (⁅x.1, y.1⁆, ⁅x.2, y.2⁆)

/-- Componentwise left Leibniz ring structure on a binary product. -/
scoped instance instLeftLeibnizRingProd {L₁ : Type v} {L₂ : Type w}
    [LeftLeibnizRing L₁] [LeftLeibnizRing L₂] : LeftLeibnizRing (L₁ × L₂) where
  add_lie x y z := Prod.ext (LeftLeibnizRing.add_lie x.1 y.1 z.1)
    (LeftLeibnizRing.add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext (LeftLeibnizRing.lie_add x.1 y.1 z.1)
    (LeftLeibnizRing.lie_add x.2 y.2 z.2)
  leibniz_lie x y z := Prod.ext (LeftLeibnizRing.leibniz_lie x.1 y.1 z.1)
    (LeftLeibnizRing.leibniz_lie x.2 y.2 z.2)

/-- Componentwise left Leibniz `R`-algebra structure on a binary product. -/
scoped instance instLeftLeibnizAlgebraProd {R : Type u} {L₁ : Type v} {L₂ : Type w}
    [CommRing R] [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂] : LeftLeibnizAlgebra R (L₁ × L₂) where
  smul_lie r x y := Prod.ext (LeftLeibnizAlgebra.smul_lie r x.1 y.1)
    (LeftLeibnizAlgebra.smul_lie r x.2 y.2)
  lie_smul r x y := Prod.ext (LeftLeibnizAlgebra.lie_smul r x.1 y.1)
    (LeftLeibnizAlgebra.lie_smul r x.2 y.2)

/-- Pointwise bracket on an indexed product of left Leibniz algebras. -/
scoped instance instBracketPi {ι : Type*} {L : ι → Type v}
    [∀ i, Bracket (L i) (L i)] : Bracket (∀ i, L i) (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆

/-- Pointwise left Leibniz ring structure on an indexed product. -/
scoped instance instLeftLeibnizRingPi {ι : Type*} {L : ι → Type v}
    [∀ i, LeftLeibnizRing (L i)] : LeftLeibnizRing (∀ i, L i) where
  add_lie x y z := funext fun i => LeftLeibnizRing.add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => LeftLeibnizRing.lie_add (x i) (y i) (z i)
  leibniz_lie x y z := funext fun i => LeftLeibnizRing.leibniz_lie (x i) (y i) (z i)

/-- Pointwise left Leibniz `R`-algebra structure on an indexed product. -/
scoped instance instLeftLeibnizAlgebraPi {R : Type u} {ι : Type*} {L : ι → Type v}
    [CommRing R] [∀ i, LeftLeibnizRing (L i)] [∀ i, LeftLeibnizAlgebra R (L i)] :
    LeftLeibnizAlgebra R (∀ i, L i) where
  smul_lie r x y := funext fun i => LeftLeibnizAlgebra.smul_lie r (x i) (y i)
  lie_smul r x y := funext fun i => LeftLeibnizAlgebra.lie_smul r (x i) (y i)

end ProdInstances

section Helpers

variable {R : Type u} [CommRing R]

private theorem isArtinianLeibniz_of_isSimple {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (hS : IsSimple R L) :
    IsArtinianLeibniz R L := by
  rw [isArtinianLeibniz_iff_antitone_terminates]
  intro I hI
  by_cases hall : ∀ n : ℕ, I n = ⊤
  · exact ⟨0, fun n _ => by rw [hall n, hall 0]⟩
  · push Not at hall
    rcases hall with ⟨m, hm⟩
    have hm_bot : I m = ⊥ := ((isSimple_def R L).mp hS).2 (I m) |>.resolve_right hm
    refine ⟨m, fun n hmn => ?_⟩
    have hn_bot : I n = ⊥ := le_bot_iff.mp (hm_bot ▸ hI hmn)
    rw [hn_bot, hm_bot]

private theorem isQuasiArtinian_of_isSimple {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (hS : IsSimple R L) :
    IsQuasiArtinian R L :=
  (isArtinianLeibniz_of_isSimple hS).isQuasiArtinian

private theorem isArtinianLeibniz_of_isSimpleLeibniz {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (hS : IsSimpleLeibniz R L) :
    IsArtinianLeibniz R L := by
  rw [isArtinianLeibniz_iff_antitone_terminates]
  intro J hJ
  have hcases := ((isSimpleLeibniz_def R L).mp hS).2
  by_cases hbot : ∃ m : ℕ, J m = ⊥
  · rcases hbot with ⟨m, hm⟩
    refine ⟨m, fun n hmn => ?_⟩
    have hn : J n = ⊥ := le_bot_iff.mp (hm ▸ hJ hmn)
    rw [hn, hm]
  · push Not at hbot
    by_cases hker : ∃ m : ℕ, J m = leibnizKernelIdeal R L
    · rcases hker with ⟨m, hm⟩
      refine ⟨m, fun n hmn => ?_⟩
      rcases hcases (J n) with h1 | h2 | h3
      · exact absurd h1 (hbot n)
      · rw [h2, hm]
      · have htop : leibnizKernelIdeal R L = ⊤ :=
          top_le_iff.mp (h3 ▸ hm ▸ hJ hmn)
        rw [h3, hm, htop]
    · push Not at hker
      have hall : ∀ n : ℕ, J n = ⊤ := fun n =>
        ((hcases (J n)).resolve_left (hbot n)).resolve_left (hker n)
      exact ⟨0, fun n _ => by rw [hall n, hall 0]⟩

private theorem isQuasiArtinian_of_isSimpleLeibniz {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (hS : IsSimpleLeibniz R L) :
    IsQuasiArtinian R L :=
  (isArtinianLeibniz_of_isSimpleLeibniz hS).isQuasiArtinian

private theorem isQuasiArtinian_subsingleton {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [Subsingleton L] :
    IsQuasiArtinian R L := by
  rw [isQuasiArtinian_iff_exists_common]
  intro I _
  refine ⟨0, fun n => ?_, fun n => ?_⟩
  · intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  · intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _

private theorem isQuasiArtinian_of_leibnizEquiv {A : Type v} {B : Type w}
    [LeftLeibnizRing A] [LeftLeibnizAlgebra R A]
    [LeftLeibnizRing B] [LeftLeibnizAlgebra R B]
    (e : LeibnizEquiv R A B) (hA : IsQuasiArtinian R A) : IsQuasiArtinian R B := by
  rw [isQuasiArtinian_iff_exists_common] at hA ⊢
  intro J hJ
  let I : ℕ → LeftLeibnizIdeal R A := fun n => (J n).comap e.toLeibnizHom
  have hI : Antitone I := fun a b hab x hx => hJ hab hx
  rcases hA I hI with ⟨s, hsL, hsR⟩
  have hsurj : Function.Surjective e.toLeibnizHom := EquivLike.surjective e
  have hmap_eq : ∀ n : ℕ, (I n).map e.toLeibnizHom = J n := by
    intro n
    ext y
    rw [LeftLeibnizIdeal.mem_map_of_surjective hsurj]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e (e.symm y) ∈ J n
      rwa [e.apply_symm_apply]
  have hder : (derivedSeries R A s).map e.toLeibnizHom = derivedSeries R B s :=
    map_derivedSeries_of_surjective hsurj s
  refine ⟨s, fun n => ?_, fun n => ?_⟩
  · have hm := LeftLeibnizIdeal.map_le_map e.toLeibnizHom (hsL n)
    rw [LeftLeibnizIdeal.map_idealBracket_of_surjective hsurj, hder, hmap_eq s, hmap_eq n] at hm
    exact hm
  · have hm := LeftLeibnizIdeal.map_le_map e.toLeibnizHom (hsR n)
    rw [LeftLeibnizIdeal.map_idealBracket_of_surjective hsurj, hder, hmap_eq s, hmap_eq n] at hm
    exact hm

private theorem isMinAbelian_of_leibnizEquiv {A : Type v} {B : Type w}
    [LeftLeibnizRing A] [LeftLeibnizAlgebra R A]
    [LeftLeibnizRing B] [LeftLeibnizAlgebra R B]
    (e : LeibnizEquiv R A B) (hA : IsMinAbelian R A) : IsMinAbelian R B := by
  rw [isMinAbelian_iff_antitone_terminates] at hA ⊢
  intro J hJ hab
  let I : ℕ → LeftLeibnizIdeal R A := fun n => (J n).comap e.toLeibnizHom
  have hI : Antitone I := fun a b hab' x hx => hJ hab' hx
  have habI : ∀ n : ℕ, IsAbelian R (I n) := by
    intro n
    rw [isAbelian_iff_bracket_eq_zero]
    intro x y
    apply Subtype.ext
    apply EquivLike.injective e
    have h0 := congrArg Subtype.val
      ((isAbelian_iff_bracket_eq_zero.mp (hab n)) ⟨e x.1, x.2⟩ ⟨e y.1, y.2⟩)
    simpa [LeibnizEquiv.map_lie] using h0
  rcases hA I hI habI with ⟨m, hm⟩
  refine ⟨m, fun n hmn => ?_⟩
  have h := hm n hmn
  ext y
  have hy := SetLike.ext_iff.mp h (e.symm y)
  simpa [I, LeftLeibnizIdeal.mem_comap, LeibnizEquiv.coe_toLeibnizHom] using hy

private theorem quotMinAbelian_quotient {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hQ : ∀ I : LeftLeibnizIdeal R L, IsMinAbelian R (L ⧸ I))
    (K : LeftLeibnizIdeal R L) (N : LeftLeibnizIdeal R (L ⧸ K)) :
    IsMinAbelian R ((L ⧸ K) ⧸ N) := by
  let M := (LeftLeibnizIdeal.comapMkQRelIso K N).1
  have hKM : K ≤ M := (LeftLeibnizIdeal.comapMkQRelIso K N).2
  have hmap : M.map K.mkQ = N := (LeftLeibnizIdeal.comapMkQRelIso K).left_inv N
  rw [← hmap]
  exact isMinAbelian_of_leibnizEquiv
    (LeftLeibnizIdeal.quotientQuotientEquivQuotient hKM).symm (hQ M)

end Helpers

section Section3Extensions

variable (R : Type u) {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- An extension of an Artinian two-sided ideal by a quasi-Artinian quotient is
quasi-Artinian. -/
theorem isQuasiArtinian_of_quotient_and_artinian_ideal (I : LeftLeibnizIdeal R L)
    (hQ : IsQuasiArtinian R (L ⧸ I)) (hI : IsArtinianLeibniz R I) :
    IsQuasiArtinian R L := by
  rw [isQuasiArtinian_iff_exists_common] at hQ ⊢
  rw [isArtinianLeibniz_iff_antitone_terminates] at hI
  intro J hJ
  let K : ℕ → LeftLeibnizIdeal R I := fun n => idealOfLe R (inf_le_right : J n ⊓ I ≤ I)
  have hK : Antitone K := fun a b hab x hx =>
    (mem_idealOfLe R _).mpr ⟨hJ hab ((mem_idealOfLe R _).mp hx).1, x.2⟩
  rcases hI K hK with ⟨s₀, hs₀⟩
  have hinf_eq : ∀ n : ℕ, s₀ ≤ n → J n ⊓ I = J s₀ ⊓ I := by
    intro n hsn
    ext x
    constructor
    · intro hx; exact ⟨hJ hsn hx.1, hx.2⟩
    · rintro ⟨hxJ, hxI⟩
      have hmem : (⟨x, hxI⟩ : I) ∈ K n := by
        rw [hs₀ n hsn]
        exact (mem_idealOfLe R _).mpr ⟨hxJ, hxI⟩
      exact (mem_idealOfLe R _).mp hmem
  let Jbar : ℕ → LeftLeibnizIdeal R (L ⧸ I) := fun n => (J n).map I.mkQ
  have hJbar : Antitone Jbar := fun a b hab => LeftLeibnizIdeal.map_le_map I.mkQ (hJ hab)
  rcases hQ Jbar hJbar with ⟨m, hmL, hmR⟩
  have hmod : ∀ n : ℕ,
      idealBracket (derivedSeries R L m) (J m) ≤ J n ⊔ I ∧
      idealBracket (J m) (derivedSeries R L m) ≤ J n ⊔ I := by
    intro n
    have hL' : (idealBracket (derivedSeries R L m) (J m)).map I.mkQ ≤ Jbar n := by
      rw [map_idealBracket_of_surjective I.mkQ_surjective,
        map_derivedSeries_of_surjective I.mkQ_surjective]
      exact hmL n
    have hR' : (idealBracket (J m) (derivedSeries R L m)).map I.mkQ ≤ Jbar n := by
      rw [map_idealBracket_of_surjective I.mkQ_surjective,
        map_derivedSeries_of_surjective I.mkQ_surjective]
      exact hmR n
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hmz : I.mkQ z ∈ Jbar n := hL' (mem_map I.mkQ hz)
      rw [← comap_map_mkQ_eq_sup I (J n)]
      exact hmz
    · have hmz : I.mkQ z ∈ Jbar n := hR' (mem_map I.mkQ hz)
      rw [← comap_map_mkQ_eq_sup I (J n)]
      exact hmz
  let q := max m s₀
  refine ⟨q, fun n => ?_, fun n => ?_⟩
  · rcases le_total n q with hnq | hqn
    · exact le_trans (idealBracket_le_right _ _) (hJ hnq)
    · have h1 : idealBracket (derivedSeries R L q) (J q) ≤ J n ⊔ I :=
        le_trans (idealBracket_mono (derivedSeries_antitone (le_max_left m s₀))
          (hJ (le_max_left m s₀))) (hmod n).1
      have h2 : idealBracket (derivedSeries R L q) (J q) ≤ J q :=
        idealBracket_le_right _ _
      have h12 : idealBracket (derivedSeries R L q) (J q) ≤ (I ⊔ J n) ⊓ J q := by
        rw [sup_comm I (J n)]
        exact le_inf h1 h2
      rw [LeftLeibnizIdeal.sup_inf_assoc_of_le I (hJ hqn)] at h12
      have hIJq : I ⊓ J q = J n ⊓ I := by
        rw [inf_comm I (J q), hinf_eq q (le_max_right m s₀),
          ← hinf_eq n (le_trans (le_max_right m s₀) hqn)]
      have hsup_eq : J n ⊔ (I ⊓ J q) = J n := by
        rw [hIJq]
        exact sup_of_le_left inf_le_left
      rwa [hsup_eq] at h12
  · rcases le_total n q with hnq | hqn
    · exact le_trans (idealBracket_le_left _ _) (hJ hnq)
    · have h1 : idealBracket (J q) (derivedSeries R L q) ≤ J n ⊔ I :=
        le_trans (idealBracket_mono (hJ (le_max_left m s₀))
          (derivedSeries_antitone (le_max_left m s₀))) (hmod n).2
      have h2 : idealBracket (J q) (derivedSeries R L q) ≤ J q :=
        idealBracket_le_left _ _
      have h12 : idealBracket (J q) (derivedSeries R L q) ≤ (I ⊔ J n) ⊓ J q := by
        rw [sup_comm I (J n)]
        exact le_inf h1 h2
      rw [LeftLeibnizIdeal.sup_inf_assoc_of_le I (hJ hqn)] at h12
      have hIJq : I ⊓ J q = J n ⊓ I := by
        rw [inf_comm I (J q), hinf_eq q (le_max_right m s₀),
          ← hinf_eq n (le_trans (le_max_right m s₀) hqn)]
      have hsup_eq : J n ⊔ (I ⊓ J q) = J n := by
        rw [hIJq]
        exact sup_of_le_left inf_le_left
      rwa [hsup_eq] at h12

/-- An extension of a quasi-Artinian two-sided ideal by a solvable quotient is
quasi-Artinian. -/
theorem isQuasiArtinian_of_quasiArtinian_ideal_and_solvable_quotient (I : LeftLeibnizIdeal R L)
    (hI : IsQuasiArtinian R I) (hQ : IsSolvable R (L ⧸ I)) :
    IsQuasiArtinian R L := by
  rw [isQuasiArtinian_iff_exists_common] at hI ⊢
  rcases isSolvable_def.mp hQ with ⟨p, hp⟩
  rw [derivedSeries_quotient_eq_bot_iff] at hp
  intro J hJ
  let K : ℕ → LeftLeibnizIdeal R I := fun n => idealOfLe R (inf_le_right : J n ⊓ I ≤ I)
  have hK : Antitone K := fun a b hab x hx =>
    (mem_idealOfLe R _).mpr ⟨hJ hab ((mem_idealOfLe R _).mp hx).1, x.2⟩
  rcases hI K hK with ⟨r, hrL, hrR⟩
  let q := p + r + 1
  have hLp : derivedSeries R L (p + r) ≤ idealDerivedSeries I r :=
    derivedSeries_add_le I hp r
  have hJpr : J (p + r + 1) ≤ J (p + r) := hJ (Nat.le_succ _)
  refine ⟨q, fun s => ?_, fun s => ?_⟩
  · have hstep : idealBracket (derivedSeries R L (p + r + 1)) (J (p + r + 1)) ≤
        idealBracket (derivedSeries R L (p + r))
          (idealBracket (derivedSeries R L (p + r)) (J (p + r))) := by
      rw [derivedSeries_succ, idealBracket_def]
      apply idealSpan_le.mpr
      rintro _ ⟨w, hw, y, hy, rfl⟩
      rw [← LeftLeibnizIdeal.mem_toSubmodule, idealBracket_self_toSubmodule] at hw
      induction hw using Submodule.span_induction with
      | mem _ ha =>
        rcases ha with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        have hid : ⁅⁅x₁, x₂⁆, y⁆ = ⁅x₁, ⁅x₂, y⁆⁆ - ⁅x₂, ⁅x₁, y⁆⁆ :=
          eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x₁ x₂ y).symm
        rw [hid]
        exact sub_mem
          (lie_mem_idealBracket hx₁ (lie_mem_idealBracket hx₂ (hJpr hy)))
          (lie_mem_idealBracket hx₂ (lie_mem_idealBracket hx₁ (hJpr hy)))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
      | smul r' _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact SMulMemClass.smul_mem r' ha
    refine le_trans hstep ?_
    rw [idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨x, hx, z, hz, rfl⟩
    obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I r x).mp (hLp hx)
    have hz_in : z ∈ J r ⊓ I := by
      have hzI : z ∈ I :=
        le_trans (idealBracket_le_left _ _) (le_trans hLp (idealDerivedSeries_le_self I r)) hz
      have hzJ : z ∈ J r :=
        le_trans (idealBracket_le_right _ _) (hJ (Nat.le_add_left r p)) hz
      exact ⟨hzJ, hzI⟩
    have hzK : (⟨z, hz_in.2⟩ : I) ∈ K r := (mem_idealOfLe R _).mpr hz_in
    have hbr : (⟨⁅x, z⁆, I.lie_mem_left hxI⟩ : I) ∈
        idealBracket (derivedSeries R I r) (K r) :=
      lie_mem_idealBracket hx' hzK
    exact ((mem_idealOfLe R _).mp (hrL s hbr)).1
  · have hstep : idealBracket (J (p + r + 1)) (derivedSeries R L (p + r + 1)) ≤
        idealBracket (idealBracket (J (p + r)) (derivedSeries R L (p + r)))
          (derivedSeries R L (p + r)) ⊔
        idealBracket (derivedSeries R L (p + r))
          (idealBracket (J (p + r)) (derivedSeries R L (p + r))) := by
      rw [derivedSeries_succ, idealBracket_def]
      apply idealSpan_le.mpr
      rintro _ ⟨y, hy, w, hw, rfl⟩
      rw [← LeftLeibnizIdeal.mem_toSubmodule, idealBracket_self_toSubmodule] at hw
      induction hw using Submodule.span_induction with
      | mem _ ha =>
        rcases ha with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [LeftLeibnizRing.leibniz_lie]
        exact add_mem
          (LeftLeibnizIdeal.mem_sup.mpr ⟨_,
            lie_mem_idealBracket (lie_mem_idealBracket (hJpr hy) hx₁) hx₂,
            0, zero_mem _, add_zero _⟩)
          (LeftLeibnizIdeal.mem_sup.mpr ⟨0, zero_mem _, _,
            lie_mem_idealBracket hx₁ (lie_mem_idealBracket (hJpr hy) hx₂),
            zero_add _⟩)
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
      | smul r' _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact SMulMemClass.smul_mem r' ha
    refine le_trans hstep (sup_le ?_ ?_)
    · rw [idealBracket_def]
      apply idealSpan_le.mpr
      rintro _ ⟨z, hz, x, hx, rfl⟩
      obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I r x).mp (hLp hx)
      have hz_in : z ∈ J r ⊓ I := by
        have hzI : z ∈ I :=
          le_trans (idealBracket_le_right _ _)
            (le_trans hLp (idealDerivedSeries_le_self I r)) hz
        have hzJ : z ∈ J r :=
          le_trans (idealBracket_le_left _ _) (hJ (Nat.le_add_left r p)) hz
        exact ⟨hzJ, hzI⟩
      have hzK : (⟨z, hz_in.2⟩ : I) ∈ K r := (mem_idealOfLe R _).mpr hz_in
      have hbr : (⟨⁅z, x⁆, I.lie_mem_right hxI⟩ : I) ∈
          idealBracket (K r) (derivedSeries R I r) :=
        lie_mem_idealBracket hzK hx'
      exact ((mem_idealOfLe R _).mp (hrR s hbr)).1
    · rw [idealBracket_def]
      apply idealSpan_le.mpr
      rintro _ ⟨x, hx, z, hz, rfl⟩
      obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I r x).mp (hLp hx)
      have hz_in : z ∈ J r ⊓ I := by
        have hzI : z ∈ I :=
          le_trans (idealBracket_le_right _ _)
            (le_trans hLp (idealDerivedSeries_le_self I r)) hz
        have hzJ : z ∈ J r :=
          le_trans (idealBracket_le_left _ _) (hJ (Nat.le_add_left r p)) hz
        exact ⟨hzJ, hzI⟩
      have hzK : (⟨z, hz_in.2⟩ : I) ∈ K r := (mem_idealOfLe R _).mpr hz_in
      have hbr : (⟨⁅x, z⁆, I.lie_mem_left hxI⟩ : I) ∈
          idealBracket (derivedSeries R I r) (K r) :=
        lie_mem_idealBracket hx' hzK
      exact ((mem_idealOfLe R _).mp (hrL s hbr)).1

/-- An extension of a Leibniz-simple two-sided ideal (`IsSimpleLeibniz`, 3-ideal lattice) by a
solvable quotient is quasi-Artinian. -/
theorem isQuasiArtinian_of_simple_ideal_and_solvable_quotient (I : LeftLeibnizIdeal R L)
    (hS : IsSimpleLeibniz R I) (hQ : IsSolvable R (L ⧸ I)) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_quasiArtinian_ideal_and_solvable_quotient R I
    (isQuasiArtinian_of_isSimpleLeibniz hS) hQ

/-- An extension of a Leibniz-simple two-sided ideal (`IsSimpleLeibniz`, 3-ideal lattice) by an
abelian quotient is quasi-Artinian. -/
theorem isQuasiArtinian_of_simple_ideal_and_abelian_quotient (I : LeftLeibnizIdeal R L)
    (hS : IsSimpleLeibniz R I) (hAb : IsAbelian R (L ⧸ I)) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_simple_ideal_and_solvable_quotient R I hS hAb.isSolvable

/-- An extension of an ideal-simple two-sided ideal (`IsSimple`, including one-dimensional
abelian ideals) by a solvable quotient is quasi-Artinian. -/
theorem isQuasiArtinian_of_idealSimple_and_solvable_quotient (I : LeftLeibnizIdeal R L)
    (hS : IsSimple R I) (hQ : IsSolvable R (L ⧸ I)) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_quasiArtinian_ideal_and_solvable_quotient R I
    (isQuasiArtinian_of_isSimple hS) hQ

/-- An extension of an ideal-simple two-sided ideal (`IsSimple`, including one-dimensional
abelian ideals) by an abelian quotient is quasi-Artinian. -/
theorem isQuasiArtinian_of_idealSimple_and_abelian_quotient (I : LeftLeibnizIdeal R L)
    (hS : IsSimple R I) (hAb : IsAbelian R (L ⧸ I)) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_idealSimple_and_solvable_quotient R I hS hAb.isSolvable

end Section3Extensions

section DirectProducts

variable (R : Type u) [CommRing R]

/-- The binary direct product of two quasi-Artinian left Leibniz algebras is quasi-Artinian. -/
theorem isQuasiArtinian_prod {L₁ : Type v} {L₂ : Type w}
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (h₁ : IsQuasiArtinian R L₁) (h₂ : IsQuasiArtinian R L₂) :
    IsQuasiArtinian R (L₁ × L₂) := by
  rw [isQuasiArtinian_iff_exists_common] at h₁ h₂ ⊢
  intro I hI
  let π₁ : LeibnizHom R (L₁ × L₂) L₁ :=
    { toLinearMap := LinearMap.fst R L₁ L₂
      map_lie' := fun _ _ => rfl }
  let π₂ : LeibnizHom R (L₁ × L₂) L₂ :=
    { toLinearMap := LinearMap.snd R L₁ L₂
      map_lie' := fun _ _ => rfl }
  have hπ₁ : Function.Surjective π₁ := fun x => ⟨(x, 0), rfl⟩
  have hπ₂ : Function.Surjective π₂ := fun y => ⟨(0, y), rfl⟩
  let I₁ : ℕ → LeftLeibnizIdeal R L₁ := fun n => (I n).map π₁
  let I₂ : ℕ → LeftLeibnizIdeal R L₂ := fun n => (I n).map π₂
  have hI₁ : Antitone I₁ := fun a b hab => LeftLeibnizIdeal.map_le_map π₁ (hI hab)
  have hI₂ : Antitone I₂ := fun a b hab => LeftLeibnizIdeal.map_le_map π₂ (hI hab)
  rcases h₁ I₁ hI₁ with ⟨m₁, hm₁L, hm₁R⟩
  rcases h₂ I₂ hI₂ with ⟨m₂, hm₂L, hm₂R⟩
  let m := max m₁ m₂
  let q := m + 1
  have hder₁ : (derivedSeries R (L₁ × L₂) m).map π₁ = derivedSeries R L₁ m :=
    map_derivedSeries_of_surjective hπ₁ m
  have hder₂ : (derivedSeries R (L₁ × L₂) m).map π₂ = derivedSeries R L₂ m :=
    map_derivedSeries_of_surjective hπ₂ m
  have hmem_fst : ∀ n : ℕ, ∀ a ∈ derivedSeries R (L₁ × L₂) m, ∀ y ∈ I (m + 1),
      ∃ z ∈ I n, z.1 = ⁅a.1, y.1⁆ := by
    intro n a ha y hy
    have ha₁ : a.1 ∈ derivedSeries R L₁ m₁ :=
      derivedSeries_antitone (le_max_left m₁ m₂) (hder₁ ▸ mem_map π₁ ha)
    have hy₁ : y.1 ∈ I₁ m₁ :=
      hI₁ (le_max_left m₁ m₂) (mem_map π₁ (hI (Nat.le_succ m) hy))
    exact (mem_map_of_surjective hπ₁).mp (hm₁L n (lie_mem_idealBracket ha₁ hy₁))
  have hmem_snd : ∀ n : ℕ, ∀ a ∈ derivedSeries R (L₁ × L₂) m, ∀ y ∈ I (m + 1),
      ∃ z ∈ I n, z.2 = ⁅a.2, y.2⁆ := by
    intro n a ha y hy
    have ha₂ : a.2 ∈ derivedSeries R L₂ m₂ :=
      derivedSeries_antitone (le_max_right m₁ m₂) (hder₂ ▸ mem_map π₂ ha)
    have hy₂ : y.2 ∈ I₂ m₂ :=
      hI₂ (le_max_right m₁ m₂) (mem_map π₂ (hI (Nat.le_succ m) hy))
    exact (mem_map_of_surjective hπ₂).mp (hm₂L n (lie_mem_idealBracket ha₂ hy₂))
  have hmem_fstR : ∀ n : ℕ, ∀ a ∈ derivedSeries R (L₁ × L₂) m, ∀ y ∈ I (m + 1),
      ∃ z ∈ I n, z.1 = ⁅y.1, a.1⁆ := by
    intro n a ha y hy
    have ha₁ : a.1 ∈ derivedSeries R L₁ m₁ :=
      derivedSeries_antitone (le_max_left m₁ m₂) (hder₁ ▸ mem_map π₁ ha)
    have hy₁ : y.1 ∈ I₁ m₁ :=
      hI₁ (le_max_left m₁ m₂) (mem_map π₁ (hI (Nat.le_succ m) hy))
    exact (mem_map_of_surjective hπ₁).mp (hm₁R n (lie_mem_idealBracket hy₁ ha₁))
  have hmem_sndR : ∀ n : ℕ, ∀ a ∈ derivedSeries R (L₁ × L₂) m, ∀ y ∈ I (m + 1),
      ∃ z ∈ I n, z.2 = ⁅y.2, a.2⁆ := by
    intro n a ha y hy
    have ha₂ : a.2 ∈ derivedSeries R L₂ m₂ :=
      derivedSeries_antitone (le_max_right m₁ m₂) (hder₂ ▸ mem_map π₂ ha)
    have hy₂ : y.2 ∈ I₂ m₂ :=
      hI₂ (le_max_right m₁ m₂) (mem_map π₂ (hI (Nat.le_succ m) hy))
    exact (mem_map_of_surjective hπ₂).mp (hm₂R n (lie_mem_idealBracket hy₂ ha₂))
  have hgen : ∀ n : ℕ, ∀ u ∈ derivedSeries R (L₁ × L₂) m, ∀ v ∈ derivedSeries R (L₁ × L₂) m,
      ∀ y ∈ I (m + 1), ⁅⁅u, v⁆, y⁆ ∈ I n ∧ ⁅y, ⁅u, v⁆⁆ ∈ I n := by
    intro n u hu v hv y hy
    rcases hmem_fst n v hv y hy with ⟨zv, hzv, hzv1⟩
    rcases hmem_fst n u hu y hy with ⟨zu, hzu, hzu1⟩
    rcases hmem_snd n v hv y hy with ⟨wv, hwv, hwv2⟩
    rcases hmem_snd n u hu y hy with ⟨wu, hwu, hwu2⟩
    rcases hmem_fstR n u hu y hy with ⟨zu', hzu', hzu'1⟩
    rcases hmem_fstR n v hv y hy with ⟨zv', hzv', hzv'1⟩
    rcases hmem_sndR n u hu y hy with ⟨wu', hwu', hwu'2⟩
    rcases hmem_sndR n v hv y hy with ⟨wv', hwv', hwv'2⟩
    have hL1 : (⁅⁅u.1, v.1⁆, y.1⁆, (0 : L₂)) ∈ I n := by
      have hid : ⁅⁅u.1, v.1⁆, y.1⁆ = ⁅u.1, ⁅v.1, y.1⁆⁆ - ⁅v.1, ⁅u.1, y.1⁆⁆ :=
        eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u.1 v.1 y.1).symm
      have heq : (⁅⁅u.1, v.1⁆, y.1⁆, (0 : L₂)) =
          ⁅(u.1, (0 : L₂)), zv⁆ - ⁅(v.1, (0 : L₂)), zu⁆ := by
        apply Prod.ext
        · change ⁅⁅u.1, v.1⁆, y.1⁆ = ⁅u.1, zv.1⁆ - ⁅v.1, zu.1⁆
          rw [hzv1, hzu1, hid]
        · simp [Bracket.bracket]
      rw [heq]
      exact sub_mem ((I n).lie_mem_right hzv) ((I n).lie_mem_right hzu)
    have hL2 : ((0 : L₁), ⁅⁅u.2, v.2⁆, y.2⁆) ∈ I n := by
      have hid : ⁅⁅u.2, v.2⁆, y.2⁆ = ⁅u.2, ⁅v.2, y.2⁆⁆ - ⁅v.2, ⁅u.2, y.2⁆⁆ :=
        eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u.2 v.2 y.2).symm
      have heq : ((0 : L₁), ⁅⁅u.2, v.2⁆, y.2⁆) =
          ⁅((0 : L₁), u.2), wv⁆ - ⁅((0 : L₁), v.2), wu⁆ := by
        apply Prod.ext
        · simp [Bracket.bracket]
        · change ⁅⁅u.2, v.2⁆, y.2⁆ = ⁅u.2, wv.2⁆ - ⁅v.2, wu.2⁆
          rw [hwv2, hwu2, hid]
      rw [heq]
      exact sub_mem ((I n).lie_mem_right hwv) ((I n).lie_mem_right hwu)
    have hR1 : (⁅y.1, ⁅u.1, v.1⁆⁆, (0 : L₂)) ∈ I n := by
      have heq : (⁅y.1, ⁅u.1, v.1⁆⁆, (0 : L₂)) =
          ⁅zu', (v.1, (0 : L₂))⁆ + ⁅(u.1, (0 : L₂)), zv'⁆ := by
        apply Prod.ext
        · change ⁅y.1, ⁅u.1, v.1⁆⁆ = ⁅zu'.1, v.1⁆ + ⁅u.1, zv'.1⁆
          rw [hzu'1, hzv'1, LeftLeibnizRing.leibniz_lie]
        · simp [Bracket.bracket]
      rw [heq]
      exact add_mem ((I n).lie_mem_left hzu') ((I n).lie_mem_right hzv')
    have hR2 : ((0 : L₁), ⁅y.2, ⁅u.2, v.2⁆⁆) ∈ I n := by
      have heq : ((0 : L₁), ⁅y.2, ⁅u.2, v.2⁆⁆) =
          ⁅wu', ((0 : L₁), v.2)⁆ + ⁅((0 : L₁), u.2), wv'⁆ := by
        apply Prod.ext
        · simp [Bracket.bracket]
        · change ⁅y.2, ⁅u.2, v.2⁆⁆ = ⁅wu'.2, v.2⁆ + ⁅u.2, wv'.2⁆
          rw [hwu'2, hwv'2, LeftLeibnizRing.leibniz_lie]
      rw [heq]
      exact add_mem ((I n).lie_mem_left hwu') ((I n).lie_mem_right hwv')
    have hsumL : ⁅⁅u, v⁆, y⁆ = (⁅⁅u.1, v.1⁆, y.1⁆, 0) + (0, ⁅⁅u.2, v.2⁆, y.2⁆) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have hsumR : ⁅y, ⁅u, v⁆⁆ = (⁅y.1, ⁅u.1, v.1⁆⁆, 0) + (0, ⁅y.2, ⁅u.2, v.2⁆⁆) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    exact ⟨hsumL ▸ add_mem hL1 hL2, hsumR ▸ add_mem hR1 hR2⟩
  have hder_q : ∀ n : ℕ, ∀ x ∈ derivedSeries R (L₁ × L₂) q, ∀ y ∈ I q,
      ⁅x, y⁆ ∈ I n ∧ ⁅y, x⁆ ∈ I n := by
    intro n x hx y hy
    let A : LeftLeibnizIdeal R (L₁ × L₂) :=
      { carrier := {x | ∀ y ∈ I q, ⁅x, y⁆ ∈ I n ∧ ⁅y, x⁆ ∈ I n}
        zero_mem' := fun _ _ => ⟨by simp, by simp⟩
        add_mem' := fun hx₁ hx₂ y hy =>
          ⟨by rw [LeftLeibnizRing.add_lie]; exact add_mem (hx₁ y hy).1 (hx₂ y hy).1,
           by rw [LeftLeibnizRing.lie_add]; exact add_mem (hx₁ y hy).2 (hx₂ y hy).2⟩
        smul_mem' := fun r _ hx y hy =>
          ⟨by rw [LeftLeibnizAlgebra.smul_lie]; exact SMulMemClass.smul_mem r (hx y hy).1,
           by rw [LeftLeibnizAlgebra.lie_smul]; exact SMulMemClass.smul_mem r (hx y hy).2⟩
        lie_mem_left' := fun {x z} hx y hy => by
          refine ⟨?_, ?_⟩
          · have hid : ⁅⁅x, z⁆, y⁆ = ⁅x, ⁅z, y⁆⁆ - ⁅z, ⁅x, y⁆⁆ :=
              eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x z y).symm
            rw [hid]
            exact sub_mem (hx ⁅z, y⁆ ((I q).lie_mem_right hy)).1
              ((I n).lie_mem_right (hx y hy).1)
          · rw [LeftLeibnizRing.leibniz_lie]
            exact add_mem ((I n).lie_mem_left (hx y hy).2)
              (hx ⁅y, z⁆ ((I q).lie_mem_left hy)).1
        lie_mem_right' := fun {z x} hx y hy => by
          refine ⟨?_, ?_⟩
          · have hid : ⁅⁅z, x⁆, y⁆ = ⁅z, ⁅x, y⁆⁆ - ⁅x, ⁅z, y⁆⁆ :=
              eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie z x y).symm
            rw [hid]
            exact sub_mem ((I n).lie_mem_right (hx y hy).1)
              (hx ⁅z, y⁆ ((I q).lie_mem_right hy)).1
          · rw [LeftLeibnizRing.leibniz_lie]
            exact add_mem (hx ⁅y, z⁆ ((I q).lie_mem_left hy)).2
              ((I n).lie_mem_right (hx y hy).2) }
    have hle : derivedSeries R (L₁ × L₂) q ≤ A := by
      rw [derivedSeries_succ, idealBracket_def]
      apply idealSpan_le.mpr
      rintro _ ⟨u, hu, v, hv, rfl⟩ y hy
      exact hgen n u hu v hv y hy
    exact hle hx y hy
  refine ⟨q, fun n => ?_, fun n => ?_⟩
  · rw [idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (hder_q n x hx y hy).1
  · rw [idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨y, hy, x, hx, rfl⟩
    exact (hder_q n x hx y hy).2

private instance instBracketPUnit : Bracket PUnit.{v + 1} PUnit.{v + 1} where
  bracket _ _ := PUnit.unit

private instance instLeftLeibnizRingPUnit : LeftLeibnizRing PUnit.{v + 1} where
  add_lie _ _ _ := rfl
  lie_add _ _ _ := rfl
  leibniz_lie _ _ _ := rfl

private instance instLeftLeibnizAlgebraPUnit : LeftLeibnizAlgebra R PUnit.{v + 1} where
  smul_lie _ _ _ := rfl
  lie_smul _ _ _ := rfl

private def piFinZeroEquiv (L : Fin 0 → Type v)
    [∀ i, LeftLeibnizRing (L i)] [∀ i, LeftLeibnizAlgebra R (L i)] :
    LeibnizEquiv R PUnit.{v + 1} (∀ i, L i) where
  toLinearEquiv :=
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
  map_lie' := fun _ _ => funext fun i => Fin.elim0 i

private def piFinSuccEquiv {n : ℕ} (L : Fin (n + 1) → Type v)
    [∀ i, LeftLeibnizRing (L i)] [∀ i, LeftLeibnizAlgebra R (L i)] :
    LeibnizEquiv R (L 0 × (∀ i : Fin n, L i.succ)) (∀ i, L i) where
  toLinearEquiv :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, fun i => f i.succ)
      left_inv := fun _ => Prod.ext rfl rfl
      right_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
      map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  map_lie' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem isQuasiArtinian_pi_fin : ∀ {_n : ℕ} (L : Fin _n → Type v)
    [∀ i, LeftLeibnizRing (L i)] [∀ i, LeftLeibnizAlgebra R (L i)],
    (∀ i, IsQuasiArtinian R (L i)) → IsQuasiArtinian R (∀ i, L i)
  | 0, L, _, _, _ =>
    isQuasiArtinian_of_leibnizEquiv (piFinZeroEquiv R L)
      (isQuasiArtinian_subsingleton (L := PUnit.{v + 1}))
  | _ + 1, L, _, _, hL =>
    isQuasiArtinian_of_leibnizEquiv (piFinSuccEquiv R L)
      (isQuasiArtinian_prod R (hL 0)
        (isQuasiArtinian_pi_fin (fun i => L i.succ) fun i => hL i.succ))

/-- Any finite indexed direct product of quasi-Artinian left Leibniz algebras is
quasi-Artinian. -/
theorem isQuasiArtinian_pi {ι : Type*} [Finite ι] {L : ι → Type v}
    [∀ i, LeftLeibnizRing (L i)] [∀ i, LeftLeibnizAlgebra R (L i)]
    (hL : ∀ i, IsQuasiArtinian R (L i)) :
    IsQuasiArtinian R (∀ i, L i) := by
  have _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let eqv0 := Equiv.piCongrLeft (fun i => L i) e
  let eqv : LeibnizEquiv R (∀ j : Fin (Fintype.card ι), L (e j)) (∀ i : ι, L i) :=
    { toEquiv := eqv0
      map_add' := fun f₁ f₂ => funext fun i => by
        rcases e.surjective i with ⟨j, rfl⟩
        simp [eqv0]
      map_smul' := fun r f => funext fun i => by
        rcases e.surjective i with ⟨j, rfl⟩
        simp [eqv0]
      map_lie' := fun f₁ f₂ => funext fun i => by
        rcases e.surjective i with ⟨j, rfl⟩
        change eqv0 (fun k => ⁅f₁ k, f₂ k⁆) (e j) = ⁅eqv0 f₁ (e j), eqv0 f₂ (e j)⁆
        simp [eqv0] }
  exact isQuasiArtinian_of_leibnizEquiv eqv (isQuasiArtinian_pi_fin R _ fun j => hL (e j))

end DirectProducts

section Section4Characterizations

variable (R : Type u) [CommRing R]

/-- Every Artinian left Leibniz algebra has the property that all of its quotients satisfy the
minimal condition on solvable two-sided ideals. -/
theorem isQuotMinSolvable_of_isArtinianLeibniz {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hArt : IsArtinianLeibniz R L) (I : LeftLeibnizIdeal R L) :
    IsMinSolvable R (L ⧸ I) := by
  rw [isMinSolvable_iff_antitone_terminates]
  rw [isArtinianLeibniz_iff_antitone_terminates] at hArt
  intro K hK _
  rcases hArt (fun n => (K n).comap I.mkQ) (fun a b hab x hx => hK hab hx) with ⟨m, hm⟩
  refine ⟨m, fun n hmn => ?_⟩
  have h := hm n hmn
  ext q
  induction q using Submodule.Quotient.induction_on with | _ x =>
  exact SetLike.ext_iff.mp h x

private theorem isAbelian_idealDerivedSeries_of_derivedSeries_succ_eq_bot {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (I : LeftLeibnizIdeal R L) (s : ℕ) (h : derivedSeries R I (s + 1) = ⊥) :
    IsAbelian R (idealDerivedSeries I s) := by
  rw [isAbelian_iff_bracket_eq_zero]
  intro x y
  obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I s x.1).mp x.2
  obtain ⟨hyI, hy'⟩ := (mem_idealDerivedSeries_iff I s y.1).mp y.2
  have hbr : ⁅(⟨x.1, hxI⟩ : I), (⟨y.1, hyI⟩ : I)⁆ ∈ derivedSeries R I (s + 1) := by
    rw [derivedSeries_succ]
    exact lie_mem_idealBracket hx' hy'
  rw [h] at hbr
  have hzero : (⟨⁅x.1, y.1⁆, I.lie_mem_left hxI⟩ : I) = 0 :=
    LeftLeibnizIdeal.mem_bot.mp hbr
  exact Subtype.ext (congrArg (Subtype.val : ↥I → L) hzero)

private theorem map_idealDerivedSeries_eq_bot_of_derivedSeries_eq_bot {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (I K : LeftLeibnizIdeal R L) (s : ℕ) (hK : idealDerivedSeries I s ≤ K) :
    derivedSeries R (I.map K.mkQ) s = ⊥ := by
  let J : LeftLeibnizIdeal R (L ⧸ K) := I.map K.mkQ
  let φ : LeibnizHom R I J :=
    { toFun := fun x => ⟨K.mkQ x.1, mem_map K.mkQ x.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      map_lie' := fun _ _ => Subtype.ext rfl }
  have hφ : Function.Surjective φ := by
    rintro ⟨_, hmem⟩
    obtain ⟨x, hx, rfl⟩ := (mem_map_of_surjective K.mkQ_surjective).mp hmem
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [← map_derivedSeries_of_surjective hφ s, eq_bot_iff]
  rintro _ hmem
  obtain ⟨x, hx, rfl⟩ := (mem_map_of_surjective hφ).mp hmem
  change φ x ∈ (⊥ : LeftLeibnizIdeal R J)
  rw [LeftLeibnizIdeal.mem_bot, Subtype.ext_iff]
  change K.mkQ x.1 = 0
  rw [K.mkQ_eq_zero_iff]
  exact hK ((mem_idealDerivedSeries_iff I s x.1).mpr ⟨x.2, hx⟩)

private theorem antitone_terminates_of_derivedSeries_eq_bot :
    ∀ (s : ℕ) {M : Type v} [LeftLeibnizRing M] [LeftLeibnizAlgebra R M],
      (∀ N : LeftLeibnizIdeal R M, IsMinAbelian R (M ⧸ N)) →
      ∀ I : ℕ → LeftLeibnizIdeal R M, Antitone I → (∀ n : ℕ, derivedSeries R (I n) s = ⊥) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m
  | 0, M, _, _, _, I, _, h0 => by
    refine ⟨0, fun n _ => ?_⟩
    have hbot : ∀ k : ℕ, I k = ⊥ := fun k => by
      ext x
      simp only [LeftLeibnizIdeal.mem_bot]
      constructor
      · intro hx
        have hx' : (⟨x, hx⟩ : I k) ∈ derivedSeries R (I k) 0 := by
          rw [derivedSeries_zero]
          exact LeftLeibnizIdeal.mem_top _
        rw [h0 k] at hx'
        have hzero : (⟨x, hx⟩ : I k) = 0 := LeftLeibnizIdeal.mem_bot.mp hx'
        exact Subtype.ext_iff.mp hzero
      · rintro rfl; exact zero_mem _
    rw [hbot n, hbot 0]
  | s + 1, M, _, _, hQ, I, hI, hs => by
    let D : ℕ → LeftLeibnizIdeal R M := fun n => idealDerivedSeries (I n) s
    have hD_anti : Antitone D := fun a b hab => idealDerivedSeries_mono (hI hab) s
    have hD_ab : ∀ n : ℕ, IsAbelian R (D n) := fun n =>
      isAbelian_idealDerivedSeries_of_derivedSeries_succ_eq_bot R (I n) s (hs n)
    have hminM : IsMinAbelian R M :=
      isMinAbelian_of_leibnizEquiv LeftLeibnizIdeal.quotEquivOfBot (hQ ⊥)
    rw [isMinAbelian_iff_antitone_terminates] at hminM
    rcases hminM D hD_anti hD_ab with ⟨r₀, hr₀⟩
    let K : LeftLeibnizIdeal R M := D r₀
    have hK_le : ∀ k : ℕ, K ≤ I (r₀ + k) := fun k => by
      have h1 : idealDerivedSeries (I (r₀ + k)) s ≤ I (r₀ + k) :=
        idealDerivedSeries_le_self (I (r₀ + k)) s
      have heq : idealDerivedSeries (I (r₀ + k)) s = idealDerivedSeries (I r₀) s :=
        hr₀ (r₀ + k) (Nat.le_add_right r₀ k)
      change idealDerivedSeries (I r₀) s ≤ I (r₀ + k)
      rwa [← heq]
    let J : ℕ → LeftLeibnizIdeal R (M ⧸ K) := fun k => (I (r₀ + k)).map K.mkQ
    have hJ_anti : Antitone J := fun a b hab =>
      LeftLeibnizIdeal.map_le_map K.mkQ (hI (Nat.add_le_add_left hab r₀))
    have hJ_der : ∀ k : ℕ, derivedSeries R (J k) s = ⊥ := fun k => by
      have hsub : idealDerivedSeries (I (r₀ + k)) s ≤ K := by
        change D (r₀ + k) ≤ D r₀
        exact le_of_eq (hr₀ (r₀ + k) (Nat.le_add_right r₀ k))
      exact map_idealDerivedSeries_eq_bot_of_derivedSeries_eq_bot R (I (r₀ + k)) K s hsub
    rcases antitone_terminates_of_derivedSeries_eq_bot s
      (quotMinAbelian_quotient hQ K) J hJ_anti hJ_der with ⟨k₀, hk₀⟩
    refine ⟨r₀ + k₀, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hJeq : J (k₀ + k) = J k₀ := hk₀ (k₀ + k) (Nat.le_add_right k₀ k)
    have hsub_eq : (⟨I (r₀ + (k₀ + k)), hK_le (k₀ + k)⟩ : Set.Ici K) =
        ⟨I (r₀ + k₀), hK_le k₀⟩ :=
      (LeftLeibnizIdeal.comapMkQRelIso K).symm.injective hJeq
    have hIeq := congrArg Subtype.val hsub_eq
    dsimp only at hIeq
    rwa [Nat.add_assoc]

/-- Every quotient of a left Leibniz algebra satisfies the minimal condition on solvable
two-sided ideals if and only if every quotient satisfies the minimal condition on abelian
two-sided ideals. -/
theorem quotMinSolvable_iff_quotMinAbelian {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    (∀ I : LeftLeibnizIdeal R L, IsMinSolvable R (L ⧸ I)) ↔
      (∀ I : LeftLeibnizIdeal R L, IsMinAbelian R (L ⧸ I)) := by
  constructor
  · intro hS K
    exact isMinAbelian_of_isMinSolvable R (L ⧸ K) (hS K)
  · intro hQ K
    rw [isMinSolvable_iff_antitone_terminates]
    intro I hI hsol
    rcases isSolvable_def.mp (hsol 0) with ⟨s, hs0⟩
    have hs_all : ∀ n : ℕ, derivedSeries R (I n) s = ⊥ := by
      intro n
      refine eq_bot_iff.mpr fun x hx => ?_
      have hsub : (I n).toLeftLeibnizSubalgebra ≤ (I 0).toLeftLeibnizSubalgebra :=
        hI (Nat.zero_le n)
      have hx0 : (⟨x.1, hsub x.2⟩ : I 0) ∈ derivedSeries R (I 0) s := by
        let ι : LeftLeibnizSubalgebra R (I 0) :=
          { toSubmodule := Submodule.comap (I 0).toSubmodule.subtype (I n).toSubmodule
            lie_mem' := fun hx' _ => (I n).lie_mem_left hx' }
        have hmem_ι : (⟨⟨x.1, hsub x.2⟩, x.2⟩ : ι) ∈ derivedSeries R ι s := by
          let e : LeibnizEquiv R (I n) ι :=
            { toLinearEquiv :=
                { toFun := fun a => ⟨⟨a.1, hsub a.2⟩, a.2⟩
                  invFun := fun b => ⟨b.1.1, b.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              map_lie' := fun _ _ => rfl }
          have hm : (derivedSeries R (I n) s).map e.toLeibnizHom = derivedSeries R ι s :=
            map_derivedSeries_of_surjective (EquivLike.surjective e) s
          rw [← hm]
          exact LeftLeibnizIdeal.mem_map e.toLeibnizHom hx
        exact derivedSeries_subalgebra_le ι s ⟨_, hmem_ι, rfl⟩
      rw [hs0] at hx0
      have hzero : (⟨x.1, hsub x.2⟩ : I 0) = 0 := LeftLeibnizIdeal.mem_bot.mp hx0
      exact Subtype.ext (congrArg (Subtype.val : ↥(I 0) → _) hzero)
    exact antitone_terminates_of_derivedSeries_eq_bot R s
      (quotMinAbelian_quotient hQ K) I hI hs_all

/-- A left Leibniz algebra is Artinian if and only if it is quasi-Artinian and every quotient
satisfies the minimal condition on abelian two-sided ideals. -/
theorem isArtinianLeibniz_iff_quotMinAbelian_and_isQuasiArtinian {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsArtinianLeibniz R L ↔
      (∀ I : LeftLeibnizIdeal R L, IsMinAbelian R (L ⧸ I)) ∧ IsQuasiArtinian R L := by
  constructor
  · intro hArt
    exact ⟨fun I => isMinAbelian_of_isMinSolvable R (L ⧸ I)
      (isQuotMinSolvable_of_isArtinianLeibniz R hArt I), hArt.isQuasiArtinian⟩
  · rintro ⟨hAb, hQA⟩
    rw [isArtinianLeibniz_iff_antitone_terminates]
    intro J hJ
    have hQA' := (isQuasiArtinian_iff_exists_common R L).mp hQA
    rcases hQA' (derivedSeries R L) derivedSeries_antitone with ⟨s, hsL, _⟩
    let I : LeftLeibnizIdeal R L := derivedSeries R L (s + 1)
    have hI_le : ∀ r : ℕ, I ≤ derivedSeries R L r := by
      intro r
      change derivedSeries R L (s + 1) ≤ derivedSeries R L r
      rw [derivedSeries_succ]
      exact hsL r
    rcases hQA' (fun n => I ⊓ J n) (fun a b hab => inf_le_inf_left I (hJ hab)) with ⟨m, hmL, _⟩
    have hIm_le : ∀ i : ℕ, idealBracket I (I ⊓ J m) ≤ I ⊓ J i := fun i =>
      le_trans (idealBracket_mono (hI_le m) le_rfl) (hmL i)
    let K : LeftLeibnizIdeal R L := ⨅ i : ℕ, (I ⊓ J i)
    have hK_le : ∀ j : ℕ, K ≤ I ⊓ J (m + j) := fun j => iInf_le (fun i => I ⊓ J i) (m + j)
    let A : ℕ → LeftLeibnizIdeal R (L ⧸ K) := fun j => (I ⊓ J (m + j)).map K.mkQ
    have hA_anti : Antitone A := fun a b hab =>
      LeftLeibnizIdeal.map_le_map K.mkQ (inf_le_inf_left I (hJ (Nat.add_le_add_left hab m)))
    have hA_ab : ∀ j : ℕ, IsAbelian R (A j) := by
      intro j
      rw [isAbelian_iff_bracket_eq_zero]
      rintro ⟨_, hmemx⟩ ⟨_, hmemy⟩
      obtain ⟨x, hx, rfl⟩ := (mem_map_of_surjective K.mkQ_surjective).mp hmemx
      obtain ⟨y, hy, rfl⟩ := (mem_map_of_surjective K.mkQ_surjective).mp hmemy
      apply Subtype.ext
      change K.mkQ ⁅x, y⁆ = 0
      rw [K.mkQ_eq_zero_iff]
      have hxI : x ∈ I := hx.1
      have hym : y ∈ I ⊓ J m := inf_le_inf_left I (hJ (Nat.le_add_right m j)) hy
      have hbr : ⁅x, y⁆ ∈ idealBracket I (I ⊓ J m) := lie_mem_idealBracket hxI hym
      exact le_iInf (fun i => hIm_le i) hbr
    have hminK : IsMinAbelian R (L ⧸ K) := hAb K
    rw [isMinAbelian_iff_antitone_terminates] at hminK
    rcases hminK A hA_anti hA_ab with ⟨j₀, hj₀⟩
    let m₀ := m + j₀
    have hinf_eq : ∀ n : ℕ, m₀ ≤ n → I ⊓ J n = I ⊓ J m₀ := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hAeq : A (j₀ + k) = A j₀ := hj₀ (j₀ + k) (Nat.le_add_right j₀ k)
      have hsub_eq : (⟨I ⊓ J (m + (j₀ + k)), hK_le (j₀ + k)⟩ : Set.Ici K) =
          ⟨I ⊓ J (m + j₀), hK_le j₀⟩ :=
        (LeftLeibnizIdeal.comapMkQRelIso K).symm.injective hAeq
      have heq := congrArg Subtype.val hsub_eq
      dsimp only at heq
      rwa [Nat.add_assoc]
    let B : ℕ → LeftLeibnizIdeal R (L ⧸ I) := fun n => (J n).map I.mkQ
    have hB_anti : Antitone B := fun a b hab => LeftLeibnizIdeal.map_le_map I.mkQ (hJ hab)
    have hQ_sol : IsSolvable R (L ⧸ I) :=
      isSolvable_def.mpr ⟨s + 1, (derivedSeries_quotient_eq_bot_iff I (s + 1)).mpr le_rfl⟩
    have hB_sol : ∀ n : ℕ, IsSolvable R (B n) := fun n =>
      isSolvable_of_subalgebra (B n).toLeftLeibnizSubalgebra hQ_sol
    have hminI : IsMinSolvable R (L ⧸ I) :=
      (quotMinSolvable_iff_quotMinAbelian R).mpr hAb I
    rw [isMinSolvable_iff_antitone_terminates] at hminI
    rcases hminI B hB_anti hB_sol with ⟨m₁, hm₁⟩
    have hsup_eq : ∀ n : ℕ, m₁ ≤ n → J n ⊔ I = J m₁ ⊔ I := by
      intro n hn
      rw [← comap_map_mkQ_eq_sup I (J n), ← comap_map_mkQ_eq_sup I (J m₁)]
      exact congrArg (LeftLeibnizIdeal.comap I.mkQ) (hm₁ n hn)
    let p := max m₀ m₁
    refine ⟨p, fun n hnp => ?_⟩
    have hm₀p : m₀ ≤ p := le_max_left m₀ m₁
    have hm₁p : m₁ ≤ p := le_max_right m₀ m₁
    have hinf_pn : I ⊓ J n = I ⊓ J p := by
      rw [hinf_eq n (le_trans hm₀p hnp), hinf_eq p hm₀p]
    have hsup_pn : J n ⊔ I = J p ⊔ I := by
      rw [hsup_eq n (le_trans hm₁p hnp), hsup_eq p hm₁p]
    have hmod : (I ⊔ J n) ⊓ J p = J n ⊔ (I ⊓ J p) :=
      LeftLeibnizIdeal.sup_inf_assoc_of_le I (hJ hnp)
    have hlhs : (I ⊔ J n) ⊓ J p = J p := by
      rw [sup_comm I (J n), hsup_pn]
      exact inf_of_le_right le_sup_left
    have hrhs : J n ⊔ (I ⊓ J p) = J n := by
      rw [← hinf_pn]
      exact sup_of_le_left inf_le_right
    rw [← hrhs, ← hmod, hlhs]

/-- If `X` is a class of left Leibniz algebras contained in the class of algebras satisfying the
minimal condition on abelian two-sided ideals, then any quasi-Artinian algebra whose quotients
all lie in `X` is Artinian. -/
theorem isArtinianLeibniz_of_isQuasiArtinian_of_quot_mem
    (X : LeibnizClass.{u, v} R)
    (hSub : ∀ (M : Type v) [LeftLeibnizRing M] [LeftLeibnizAlgebra R M], X M → IsMinAbelian R M)
    {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hQA : IsQuasiArtinian R L)
    (hQuot : ∀ I : LeftLeibnizIdeal R L, X (L ⧸ I)) :
    IsArtinianLeibniz R L :=
  (isArtinianLeibniz_iff_quotMinAbelian_and_isQuasiArtinian R).mpr
    ⟨fun I => hSub _ (hQuot I), hQA⟩

/-- If `X` is a `Q`-closed class of left Leibniz algebras contained in the class of algebras
satisfying the minimal condition on abelian two-sided ideals, then any quasi-Artinian algebra in
`X` is Artinian. -/
theorem isArtinianLeibniz_of_isQuasiArtinian_of_isQClosed
    (X : LeibnizClass.{u, v} R)
    (hQ : IsQClosed R X)
    (hSub : ∀ (M : Type v) [LeftLeibnizRing M] [LeftLeibnizAlgebra R M], X M → IsMinAbelian R M)
    {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hQA : IsQuasiArtinian R L)
    (hXL : X L) :
    IsArtinianLeibniz R L :=
  isArtinianLeibniz_of_isQuasiArtinian_of_quot_mem R X hSub hQA
    ((quotClass_def R X L).mp (((isQClosed_def R X).mp hQ L).mpr hXL))

end Section4Characterizations

end Papers.arxiv_2605_29865
