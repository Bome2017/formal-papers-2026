module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19057.LayoutLattice

/-!
# The Layout Coset Theorem, Counterexamples, and Sharp Repairs

Formalizes coset-constant layouts on `ℤ × ℤ` and on even checkerboard tori, the layout coset
theorem (unconditional sufficiency on `ℤ²` and all even tori, exact static step-sum
characterization via `fullOddDiffLattice`, and exact ordered-pair schedule characterization via
`oddDiffLattice`), row-alternating commutation for all five benchmark words, and genuine
counterexamples (`wordNESW` and `wordNSE`) to the literal static equivalence under standard Lean
axioms, following Rowshan (`arXiv:2602.19057v1`, Section III and Appendix B):

1. **Coset-constant layouts**: `IsCosetConstantInfLayout`, `torusLatticeSubgroup`, and
   `IsCosetConstantTorusLayout`.
2. **Theorem 1 sufficiency and sharp characterizations**:
   `isInfStepSumCommuting_iff_cosetConstant_full`,
   `isInfStepSumCommuting_iff_cosetConstant_of_disjoint`,
   `isInfStepSumCommuting_of_cosetConstant`, `isCommutingTorusLayout_of_cosetConstant_full`,
   `isCommutingTorusLayout_of_cosetConstant`, `isCosetConstant_rowAlternating_of_two_dvd_snd`,
   `rowAlternating_commutes_word*` for all five representative words,
   `IsScheduleCompatibleInfLayout`, and `isScheduleCompatibleInfLayout_iff_cosetConstant`.
3. **Counterexamples 1a (`wordNESW`) and 1b (`wordNSE`)**:
   `counterexample_wordNESW_commutes_not_cosetConstant` and
   `counterexample_wordNSE_cosetConstant_not_setSupportCommuting`.

## Main declarations

* `Papers.arxiv_2602_19057.IsCosetConstantInfLayout`,
  `Papers.arxiv_2602_19057.torusLatticeSubgroup`,
  `Papers.arxiv_2602_19057.IsCosetConstantTorusLayout`.
* `Papers.arxiv_2602_19057.isInfStepSumCommuting_iff_cosetConstant_full`,
  `Papers.arxiv_2602_19057.isInfStepSumCommuting_iff_cosetConstant_of_disjoint`,
  `Papers.arxiv_2602_19057.isInfStepSumCommuting_of_cosetConstant`,
  `Papers.arxiv_2602_19057.isCommutingTorusLayout_of_cosetConstant_full`,
  `Papers.arxiv_2602_19057.isCommutingTorusLayout_of_cosetConstant`,
  `Papers.arxiv_2602_19057.IsScheduleCompatibleInfLayout`,
  `Papers.arxiv_2602_19057.isScheduleCompatibleInfLayout_iff_cosetConstant`.
* `Papers.arxiv_2602_19057.counterexample_wordNESW_commutes_not_cosetConstant`,
  `Papers.arxiv_2602_19057.counterexample_wordNSE_cosetConstant_not_setSupportCommuting`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

* In Theorem 1 (`\label{thm:layout}`, Appendix B `\label{app:layout}`), ordered-pair multiplicity
  `μ(v)` differs from static overlap parity `|S_a ∩ S_b| mod 2` when `v` and `-v` both have odd
  multiplicity (`wordNESW`) or when backtracking repeats an offset (`wordNSE`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset

private lemma even_sum_of_mem_span {S : Set (ℤ × ℤ)} (hS : ∀ v ∈ S, Even (v.1 + v.2))
    {v : ℤ × ℤ} (hv : v ∈ Submodule.span ℤ S) : Even (v.1 + v.2) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact Even.zero
  | add x y _ _ hx hy =>
    have hsum : (x + y).1 + (x + y).2 = (x.1 + x.2) + (y.1 + y.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    exact hsum ▸ hx.add hy
  | smul c x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨c * k, by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, hk]⟩

private lemma card_filter_prodComm {α : Type*} [Fintype α] (P : α → α → Prop)
    [DecidablePred fun p : α × α ↦ P p.1 p.2] [DecidablePred fun p : α × α ↦ P p.2 p.1] :
    ((Finset.univ : Finset (α × α)).filter fun p ↦ P p.1 p.2).card =
      ((Finset.univ : Finset (α × α)).filter fun p ↦ P p.2 p.1).card :=
  Finset.card_equiv (Equiv.prodComm α α) fun _ ↦ by simp

private lemma span_eq_pair {S : Finset (ℤ × ℤ)} {L : Submodule ℤ (ℤ × ℤ)} {g₁ g₂ : ℤ × ℤ}
    (hL : L = Submodule.span ℤ ({g₁, g₂} : Set (ℤ × ℤ)))
    (hsub : ∀ v ∈ S, v ∈ L) (hg₁ : g₁ ∈ Submodule.span ℤ (S : Set (ℤ × ℤ)))
    (hg₂ : g₂ ∈ Submodule.span ℤ (S : Set (ℤ × ℤ))) :
    Submodule.span ℤ (S : Set (ℤ × ℤ)) = L := by
  apply le_antisymm (Submodule.span_le.mpr fun v hv ↦ hsub v hv)
  rw [hL, Submodule.span_le]; rintro v (rfl | rfl) <;> assumption

/-! ### Layout coset theorem, counterexamples, and sharp repairs -/

/-- A layout `α` on `InfAncillaSite` is constant on cosets of `L` when `a - b ∈ L → α a = α b`. -/
def IsCosetConstantInfLayout (L : Submodule ℤ (ℤ × ℤ)) (α : InfLayout) : Prop :=
  ∀ a b : InfAncillaSite, a.1 - b.1 ∈ L → α a = α b

theorem isCosetConstantInfLayout_def (L : Submodule ℤ (ℤ × ℤ)) (α : InfLayout) :
    IsCosetConstantInfLayout L α ↔ ∀ a b : InfAncillaSite, a.1 - b.1 ∈ L → α a = α b := by rfl

/-- Image subgroup of an integer lattice `L ≤ ℤ × ℤ` inside `ZMod Lx × ZMod Ly`. -/
def torusLatticeSubgroup (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    AddSubgroup (TorusSite Lx Ly) :=
  L.toAddSubgroup.map (intToTorusAddMonoidHom Lx Ly)

theorem torusLatticeSubgroup_def (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    torusLatticeSubgroup Lx Ly L = L.toAddSubgroup.map (intToTorusAddMonoidHom Lx Ly) := by rfl

@[simp, grind =]
theorem mem_torusLatticeSubgroup_iff {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    {p : TorusSite Lx Ly} :
    p ∈ torusLatticeSubgroup Lx Ly L ↔ ∃ v ∈ L, intToTorusAddMonoidHom Lx Ly v = p :=
  AddSubgroup.mem_map

/-- A torus layout `α` is constant on cosets of `L` when `a - b` in the torus image of `L` implies
`α a = α b`. -/
def IsCosetConstantTorusLayout (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (α : TorusLayout Lx Ly) : Prop :=
  ∀ a b : AncillaSite Lx Ly, a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly L → α a = α b

theorem isCosetConstantTorusLayout_def (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (α : TorusLayout Lx Ly) :
    IsCosetConstantTorusLayout Lx Ly L α ↔
      ∀ a b : AncillaSite Lx Ly, a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly L → α a = α b := by rfl

private def shiftInfAncilla (a : InfAncillaSite) (v : ℤ × ℤ)
    (hv : Even (v.1 + v.2)) : InfAncillaSite :=
  ⟨a.1 + v, by
    rw [isInfAncillaSite_def]
    have hsum : (a.1 + v).1 + (a.1 + v).2 = (a.1.1 + a.1.2) + (v.1 + v.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    exact hsum ▸ a.2.add_even hv⟩

private lemma isCosetConstantInfLayout_span_of_mem {S : Set (ℤ × ℤ)}
    (hpar : ∀ v ∈ S, Even (v.1 + v.2)) {α : InfLayout}
    (hgen : ∀ v (hv : v ∈ S) (a : InfAncillaSite),
      α (shiftInfAncilla a v (hpar v hv)) = α a) :
    IsCosetConstantInfLayout (Submodule.span ℤ S) α := by
  have hspan : ∀ v (hv : v ∈ Submodule.span ℤ S) (a : InfAncillaSite),
      α (shiftInfAncilla a v (even_sum_of_mem_span hpar hv)) = α a := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => exact fun a ↦ congrArg α (Subtype.ext (add_zero a.1))
    | add x y hx_m hy_m hx hy =>
      intro a
      have hcomp :
          shiftInfAncilla a (x + y) (even_sum_of_mem_span hpar (add_mem hx_m hy_m)) =
            shiftInfAncilla (shiftInfAncilla a x (even_sum_of_mem_span hpar hx_m)) y
              (even_sum_of_mem_span hpar hy_m) := Subtype.ext (add_assoc a.1 x y).symm
      rw [hcomp, hy, hx]
    | smul c x hx_m hx =>
      have hsmul : ∀ m : ℤ, m • x ∈ Submodule.span ℤ S := fun m ↦ Submodule.smul_mem _ m hx_m
      have hpos : ∀ n : ℕ, ∀ a : InfAncillaSite,
          α (shiftInfAncilla a ((n : ℤ) • x) (even_sum_of_mem_span hpar (hsmul n))) = α a := by
        intro n; induction n with
        | zero => exact fun a ↦ congrArg α (Subtype.ext (by simp [shiftInfAncilla]))
        | succ n ih =>
          intro a
          have hstep : shiftInfAncilla a (((n + 1 : ℕ) : ℤ) • x)
              (even_sum_of_mem_span hpar (hsmul ((n + 1 : ℕ) : ℤ))) = shiftInfAncilla
              (shiftInfAncilla a ((n : ℤ) • x) (even_sum_of_mem_span hpar (hsmul n))) x
              (even_sum_of_mem_span hpar hx_m) := Subtype.ext (by
                dsimp only [shiftInfAncilla]; push_cast; rw [add_smul, one_smul, add_assoc])
          rw [hstep, hx, ih]
      rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
      · exact hpos n
      · intro a
        let b := shiftInfAncilla a ((-(n : ℤ)) • x) (even_sum_of_mem_span hpar (hsmul (-(n : ℤ))))
        have hb : shiftInfAncilla b ((n : ℤ) • x) (even_sum_of_mem_span hpar (hsmul n)) = a :=
          Subtype.ext (by
            dsimp only [b, shiftInfAncilla]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])
        exact (hpos n b).symm.trans (congrArg α hb)
  intro a b hab
  exact (Subtype.ext (add_sub_cancel b.1 a.1) :
    shiftInfAncilla b (a.1 - b.1) (even_sum_of_mem_span hpar hab) = a) ▸ hspan (a.1 - b.1) hab b

private lemma infStepOverlap_eq_fullDiffMultiplicity (W : DirectionWord) (a b : InfAncillaSite) :
    infStepOverlap W a b = (fullDiffMultiplicity W (b.1 - a.1) : ZMod 2) := by
  rw [infStepOverlap_def, ← Finset.sum_product', fullDiffMultiplicity_def]
  simp only [Finset.univ_product_univ, Finset.sum_boole,
    card_filter_prodComm (fun i j : Fin W.length ↦ routeOffset W i - routeOffset W j = b.1 - a.1)]

/-- Exact static step-sum CSS commutation characterization on `ℤ × ℤ` via `fullOddDiffLattice`. -/
theorem isInfStepSumCommuting_iff_cosetConstant_full (W : DirectionWord) (α : InfLayout) :
    IsInfStepSumCommuting W α ↔ IsCosetConstantInfLayout (fullOddDiffLattice W) α := by
  constructor
  · intro hcomm; rw [fullOddDiffLattice_def]
    refine isCosetConstantInfLayout_span_of_mem
      (fun _ hv ↦ even_sum_of_mem_fullOddDiffSet hv) fun v hv a ↦ ?_
    obtain ⟨_, hodd⟩ := mem_fullOddDiffSet_iff.mp hv
    let b := shiftInfAncilla a v (even_sum_of_mem_fullOddDiffSet hv)
    have hba : b.1 - a.1 = v := by dsimp only [b, shiftInfAncilla]; abel
    have hab : a.1 - b.1 = -v := by dsimp only [b, shiftInfAncilla]; abel
    by_contra hne
    rcases hpa : α a with _ | _ <;> rcases hpb : α b with _ | _
    · exact hne (hpb.trans hpa.symm)
    · have h0 := (isInfStepSumCommuting_def W α).mp hcomm a b hpa hpb
      rw [infStepOverlap_eq_fullDiffMultiplicity, hba, ZMod.natCast_eq_zero_iff,
        ← even_iff_two_dvd] at h0
      exact (Nat.not_even_iff_odd.mpr hodd) h0
    · have h0 := (isInfStepSumCommuting_def W α).mp hcomm b a hpb hpa
      rw [infStepOverlap_eq_fullDiffMultiplicity, hab, fullDiffMultiplicity_neg,
        ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at h0
      exact (Nat.not_even_iff_odd.mpr hodd) h0
    · exact hne (hpb.trans hpa.symm)
  · intro hcoset
    rw [isInfStepSumCommuting_def]
    intro a b ha hb
    rw [infStepOverlap_eq_fullDiffMultiplicity, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    by_contra hnot_ev
    have hodd : Odd (fullDiffMultiplicity W (b.1 - a.1)) := Nat.not_even_iff_odd.mp hnot_ev
    have hne : b.1 - a.1 ≠ 0 := fun h0 ↦ by
      have heq : a = b := Subtype.ext (sub_eq_zero.mp h0).symm
      rw [heq, hb] at ha; exact PauliType.noConfusion ha
    have hab : a.1 - b.1 ∈ fullOddDiffLattice W := by
      have hmem : b.1 - a.1 ∈ fullOddDiffLattice W := by
        rw [fullOddDiffLattice_def]
        exact Submodule.subset_span (mem_fullOddDiffSet_iff.mpr ⟨hne, hodd⟩)
      simpa [neg_sub] using neg_mem hmem
    have heq := hcoset a b hab
    rw [ha, hb] at heq; exact PauliType.noConfusion heq

theorem isInfStepSumCommuting_iff_cosetConstant_of_disjoint {W : DirectionWord} {α : InfLayout}
    (hdisj : Disjoint (oddDiffSet W) ((oddDiffSet W).image Neg.neg)) :
    IsInfStepSumCommuting W α ↔ IsCosetConstantInfLayout (oddDiffLattice W) α := by
  rw [isInfStepSumCommuting_iff_cosetConstant_full, fullOddDiffLattice_eq_oddDiffLattice hdisj]

/-- Unconditional sufficiency on `ℤ × ℤ` for coset-constant layouts of `oddDiffLattice W`. -/
theorem isInfStepSumCommuting_of_cosetConstant {W : DirectionWord} {α : InfLayout}
    (hcoset : IsCosetConstantInfLayout (oddDiffLattice W) α) :
    IsInfStepSumCommuting W α := by
  rw [isInfStepSumCommuting_iff_cosetConstant_full]
  exact fun a b hab ↦ hcoset a b (fullOddDiffLattice_le_oddDiffLattice W hab)

/-- Any torus layout constant on cosets of `fullOddDiffLattice W` commutes on every even torus. -/
theorem isCommutingTorusLayout_of_cosetConstant_full (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcoset : IsCosetConstantTorusLayout Lx Ly (fullOddDiffLattice W) α) :
    IsCommutingTorusLayout Lx Ly hLx hLy W α := by
  rw [isCommutingTorusLayout_iff_dotProduct]; intro a b
  rw [routeCheckRow_dotProduct, ← Finset.sum_product']
  let f : Fin W.length × Fin W.length → ℤ × ℤ := fun p ↦ routeOffset W p.1 - routeOffset W p.2
  have hterm : ∀ p : Fin W.length × Fin W.length,
      (if (((routeOffset W p.1).1 - (routeOffset W p.2).1 : ℤ) : ZMod Lx) = b.1.1.1 - a.1.1.1 ∧
          (((routeOffset W p.1).2 - (routeOffset W p.2).2 : ℤ) : ZMod Ly) = b.1.1.2 - a.1.1.2
        then (1 : ZMod 2) else 0) =
        if intToTorusAddMonoidHom Lx Ly (f p) = b.1.1 - a.1.1 then 1 else 0 := fun p ↦
    ite_congr (propext (by
      rw [intToTorusAddMonoidHom_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      dsimp only [f]; rw [Prod.fst_sub, Prod.snd_sub])) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [Finset.univ_product_univ]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f)
      (fun p _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ p))]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hproj : intToTorusAddMonoidHom Lx Ly v = b.1.1 - a.1.1
  · have hrew : ∀ p ∈ Finset.univ.filter (fun p ↦ f p = v),
        (if intToTorusAddMonoidHom Lx Ly (f p) = b.1.1 - a.1.1 then (1 : ZMod 2) else 0) = 1 :=
      fun p hp ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ((Finset.mem_filter.mp hp).2 ▸ hproj))
    have hcard : (Finset.univ.filter (fun p ↦ f p = v)).card = fullDiffMultiplicity W v := by
      rw [fullDiffMultiplicity_def]
      exact card_filter_prodComm (fun i j : Fin W.length ↦ routeOffset W i - routeOffset W j = v)
    rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_one, hcard,
      ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    by_contra hnot_ev
    have hodd : Odd (fullDiffMultiplicity W v) := Nat.not_even_iff_odd.mp hnot_ev
    have hv0 : v ≠ 0 := by
      rintro rfl; rw [map_zero] at hproj
      have hab : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hproj.symm).symm
      have hx := a.2; rw [hab, b.2] at hx; exact PauliType.noConfusion hx
    have htorus : a.1.1 - b.1.1 ∈ torusLatticeSubgroup Lx Ly (fullOddDiffLattice W) :=
      mem_torusLatticeSubgroup_iff.mpr ⟨-v, neg_mem (by
        rw [fullOddDiffLattice_def]
        exact Submodule.subset_span (mem_fullOddDiffSet_iff.mpr ⟨hv0, hodd⟩)),
        by rw [map_neg, hproj, neg_sub]⟩
    have heq := hcoset a.1 b.1 htorus
    rw [a.2, b.2] at heq; exact PauliType.noConfusion heq
  · exact Finset.sum_eq_zero fun p hp ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hproj ((Finset.mem_filter.mp hp).2 ▸ h))

/-- Unconditional torus sufficiency: any torus layout constant on cosets of `oddDiffLattice W`
satisfies `IsCommutingTorusLayout` on every even torus. -/
theorem isCommutingTorusLayout_of_cosetConstant (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcoset : IsCosetConstantTorusLayout Lx Ly (oddDiffLattice W) α) :
    IsCommutingTorusLayout Lx Ly hLx hLy W α :=
  isCommutingTorusLayout_of_cosetConstant_full Lx Ly hLx hLy W α fun a b hab ↦
    hcoset a b (AddSubgroup.map_mono (fullOddDiffLattice_le_oddDiffLattice W) hab)

theorem isCosetConstant_rowAlternating_of_two_dvd_snd (Lx Ly : ℕ) [NeZero Ly]
    (hLy : Even Ly) {L : Submodule ℤ (ℤ × ℤ)} (hL : ∀ v ∈ L, 2 ∣ v.2) :
    IsCosetConstantTorusLayout Lx Ly L (rowAlternatingLayout Lx Ly) := by
  intro a b hab
  obtain ⟨v, hv, hproj⟩ := mem_torusLatticeSubgroup_iff.mp hab
  rw [intToTorusAddMonoidHom_apply] at hproj
  have hv2 : v.2 % 2 = 0 := Int.emod_eq_zero_of_dvd (hL v hv)
  have hy_eq : a.1.2 = b.1.2 + (v.2 : ZMod Ly) := eq_add_of_sub_eq' (congrArg Prod.snd hproj).symm
  have := zmod_val_add_mod_two hLy b.1.2 (v.2 : ZMod Ly)
  have := zmod_val_intCast_mod_two hLy v.2
  have hpar : Even a.1.2.val ↔ Even b.1.2.val := by rw [Nat.even_iff, Nat.even_iff, hy_eq]; omega
  simp only [rowAlternatingLayout_apply, hpar]

theorem rowAlternating_commutes_wordNE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordNE2N (rowAlternatingLayout Lx Ly) :=
  isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy wordNE2N _
    (oddDiffLattice_wordNE2N.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd Lx Ly hLy
      fun _ hv ↦ (mem_evenSquareLattice_iff.mp hv).2)

theorem rowAlternating_commutes_wordNE3N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordNE3N (rowAlternatingLayout Lx Ly) :=
  isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy wordNE3N _
    (oddDiffLattice_wordNE3N.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd Lx Ly hLy
      fun _ hv ↦ (mem_shearedFourTwoLattice_iff.mp hv).1)

theorem rowAlternating_commutes_wordN2E2N2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordN2E2N2 (rowAlternatingLayout Lx Ly) :=
  isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy wordN2E2N2 _
    (oddDiffLattice_wordN2E2N2.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd Lx Ly hLy
      fun _ hv ↦ (mem_evenSquareLattice_iff.mp hv).2)

theorem rowAlternating_commutes_wordN2E3N2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordN2E3N2 (rowAlternatingLayout Lx Ly) :=
  isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy wordN2E3N2 _
    (oddDiffLattice_wordN2E3N2.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd Lx Ly hLy
      fun _ hv ↦ (mem_shearedFourTwoLattice_iff.mp hv).1)

theorem rowAlternating_commutes_wordNE2NE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy wordNE2NE2N (rowAlternatingLayout Lx Ly) :=
  isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy wordNE2NE2N _
    (oddDiffLattice_wordNE2NE2N.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd Lx Ly hLy
      fun _ hv ↦ (mem_shearedFourTwoLattice_iff.mp hv).1)

/-- Ordered-pair schedule compatibility on `ℤ × ℤ`: opposite-type ancillas `a, b` never have odd
ordered-pair difference multiplicity `μ(b - a)`. -/
def IsScheduleCompatibleInfLayout (W : DirectionWord) (α : InfLayout) : Prop :=
  ∀ a b : InfAncillaSite, α a ≠ α b → Even (diffMultiplicity W (b.1 - a.1))

theorem isScheduleCompatibleInfLayout_def (W : DirectionWord) (α : InfLayout) :
    IsScheduleCompatibleInfLayout W α ↔
      ∀ a b : InfAncillaSite, α a ≠ α b → Even (diffMultiplicity W (b.1 - a.1)) := by rfl

/-- Exact ordered-pair schedule compatibility characterization on `ℤ × ℤ` via `oddDiffLattice`. -/
theorem isScheduleCompatibleInfLayout_iff_cosetConstant (W : DirectionWord) (α : InfLayout) :
    IsScheduleCompatibleInfLayout W α ↔ IsCosetConstantInfLayout (oddDiffLattice W) α := by
  constructor
  · intro hsched; rw [oddDiffLattice_def]
    refine isCosetConstantInfLayout_span_of_mem
      (fun _ hv ↦ even_sum_of_mem_oddDiffSet hv) fun v hv a ↦ ?_
    let b := shiftInfAncilla a v (even_sum_of_mem_oddDiffSet hv)
    have hba : b.1 - a.1 = v := by dsimp only [b, shiftInfAncilla]; abel
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr (mem_oddDiffSet_iff.mp hv)) (hba ▸ hsched a b (Ne.symm hne))
  · intro hcoset a b hne; by_contra hnot_ev
    have hodd : Odd (diffMultiplicity W (b.1 - a.1)) := Nat.not_even_iff_odd.mp hnot_ev
    have hmem : a.1 - b.1 ∈ oddDiffLattice W := by
      have hb : b.1 - a.1 ∈ oddDiffLattice W := by
        rw [oddDiffLattice_def]; exact Submodule.subset_span (mem_oddDiffSet_iff.mpr hodd)
      simpa [neg_sub] using neg_mem hb
    exact hne (hcoset a b hmem)

/-! ### Counterexamples (`wordNESW` and `wordNSE`) to literal static equivalence -/

theorem nodup_routeOffsets_wordNESW : (routeOffsets wordNESW).Nodup := by decide

theorem mem_oddDiffSet_wordNESW : ((1, 1) : ℤ × ℤ) ∈ oddDiffSet wordNESW := by
  rw [mem_oddDiffSet_iff, diffMultiplicity_def]; decide

theorem fullOddDiffLattice_wordNESW : fullOddDiffLattice wordNESW = evenSquareLattice := by
  have hset : fullOddDiffSet wordNESW = {(2, 0), (-2, 0), (0, 2), (0, -2)} := by
    simp only [fullOddDiffSet_def, fullDiffMultiplicity_def]; decide
  rw [fullOddDiffLattice_def, hset]
  refine span_eq_pair evenSquareLattice_def (fun v hv ↦ ?_)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rw [mem_evenSquareLattice_iff] <;> omega

/-- Opposite-pair cancellation witness (`wordNESW`): `infRowAlternatingLayout` commutes on `ℤ²`
and `ZMod 8 × ZMod 6` yet fails to be constant on cosets of `oddDiffLattice wordNESW`. -/
theorem counterexample_wordNESW_commutes_not_cosetConstant :
    IsInfStepSumCommuting wordNESW infRowAlternatingLayout ∧
      IsInfSetSupportCommuting wordNESW infRowAlternatingLayout ∧
      IsCommutingTorusLayout 8 6 (by decide) (by decide) wordNESW (rowAlternatingLayout 8 6) ∧
      ¬ IsCosetConstantInfLayout (oddDiffLattice wordNESW) infRowAlternatingLayout ∧
      ¬ IsCosetConstantTorusLayout 8 6 (oddDiffLattice wordNESW) (rowAlternatingLayout 8 6) := by
  have hstep : IsInfStepSumCommuting wordNESW infRowAlternatingLayout := by
    rw [isInfStepSumCommuting_iff_cosetConstant_full, fullOddDiffLattice_wordNESW]; intro a b hab
    have hy : 2 ∣ a.1.2 - b.1.2 := Prod.snd_sub a.1 b.1 ▸ (mem_evenSquareLattice_iff.mp hab).2
    have hpar : Even a.1.2 ↔ Even b.1.2 := by rw [Int.even_iff, Int.even_iff]; omega
    simp only [infRowAlternatingLayout_apply, hpar]
  refine ⟨hstep, (isInfStepSumCommuting_iff_setSupport nodup_routeOffsets_wordNESW).mp hstep,
    isCommutingTorusLayout_of_cosetConstant_full 8 6 (by decide) (by decide) wordNESW _
      (fullOddDiffLattice_wordNESW.symm ▸ isCosetConstant_rowAlternating_of_two_dvd_snd 8 6
        (by decide) fun _ hv ↦ (mem_evenSquareLattice_iff.mp hv).2), ?_, ?_⟩
  · intro hcoset
    have hab : ((⟨(1, 0), by decide⟩ : InfAncillaSite).1 -
        (⟨(0, -1), by decide⟩ : InfAncillaSite).1) ∈ oddDiffLattice wordNESW := by
      rw [oddDiffLattice_def]
      exact (show ((1, 0) : ℤ × ℤ) - (0, -1) = (1, 1) by decide) ▸
        Submodule.subset_span mem_oddDiffSet_wordNESW
    exact absurd (hcoset ⟨(1, 0), by decide⟩ ⟨(0, -1), by decide⟩ hab) (by decide)
  · intro hcoset
    have hab : ((⟨(1, 0), by decide⟩ : AncillaSite 8 6).1 -
        (⟨(0, 5), by decide⟩ : AncillaSite 8 6).1) ∈
        torusLatticeSubgroup 8 6 (oddDiffLattice wordNESW) :=
      mem_torusLatticeSubgroup_iff.mpr ⟨(1, 1), by
        rw [oddDiffLattice_def]; exact Submodule.subset_span mem_oddDiffSet_wordNESW,
        by rw [intToTorusAddMonoidHom_apply]; decide⟩
    exact absurd (hcoset ⟨(1, 0), by decide⟩ ⟨(0, 5), by decide⟩ hab) (by decide)

theorem oddDiffSet_wordNSE : oddDiffSet wordNSE = {(0, 0)} := by
  simp only [oddDiffSet_def, diffMultiplicity_def]; decide

theorem fullOddDiffSet_wordNSE : fullOddDiffSet wordNSE = ∅ := by
  simp only [fullOddDiffSet_def, fullDiffMultiplicity_def]; decide

theorem oddDiffLattice_wordNSE : oddDiffLattice wordNSE = ⊥ := by
  rw [oddDiffLattice_def, oddDiffSet_wordNSE, Finset.coe_singleton,
    Submodule.span_singleton_eq_bot]; rfl

/-- Backtracking repeated-offset witness (`wordNSE`): backtracking collapses
`oddDiffLattice wordNSE` to `⊥`, yet set-support overlap fails commutation with intersection
cardinality `1`. -/
theorem counterexample_wordNSE_cosetConstant_not_setSupportCommuting :
    IsCosetConstantInfLayout (oddDiffLattice wordNSE) infRowAlternatingLayout ∧
      (∀ α : InfLayout, IsInfStepSumCommuting wordNSE α) ∧
      ¬ IsInfSetSupportCommuting wordNSE infRowAlternatingLayout := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCosetConstantInfLayout_def, oddDiffLattice_wordNSE]
    intro a b hab; rw [Submodule.mem_bot, sub_eq_zero] at hab
    exact congrArg infRowAlternatingLayout (Subtype.ext hab)
  · intro α
    rw [isInfStepSumCommuting_iff_cosetConstant_full, fullOddDiffLattice_def,
      fullOddDiffSet_wordNSE, Finset.coe_empty, Submodule.span_empty, isCosetConstantInfLayout_def]
    intro a b hab; rw [Submodule.mem_bot, sub_eq_zero] at hab
    exact congrArg α (Subtype.ext hab)
  · intro hset
    let a : InfAncillaSite := ⟨(1, 0), by decide⟩
    let b : InfAncillaSite := ⟨(2, -1), by decide⟩
    have hev := (isInfSetSupportCommuting_def _ _).mp hset a b (by decide) (by decide)
    have hinter : infTranslatedSupport wordNSE a ∩ infTranslatedSupport wordNSE b =
        {⟨(2, 0), by decide⟩} := by
      ext d
      simp only [Finset.mem_inter, mem_infTranslatedSupport_iff, Finset.mem_singleton,
        Subtype.ext_iff, (show supportPattern wordNSE = {(0, 1), (1, 0)} by decide),
        Finset.mem_insert, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      dsimp only [a, b]; omega
    rw [hinter, Finset.card_singleton] at hev
    exact absurd hev (by decide)

end Papers.arxiv_2602_19057
