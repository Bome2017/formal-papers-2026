module

public import Papers.arxiv_2604_13089.SaturatedModel
public import Papers.arxiv_2604_13089.AreaPreservingDiskDiff
public import Papers.arxiv_2604_13089.HamiltonianHoferMetric

/-!
# Large Metric Spaces and Shnirelman's Conjecture (Section 1.7)

This module formalizes Section 1.7 (`main.tex:281–285`) of Alexander Shnirelman's paper *On the
Structure of Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`):

- **Asymptotic largeness (`IsAsymptoticallyLargerThan`)**: a pointed pseudometric space $(X, O)$
  is asymptotically large with respect to an ultraproduct nonstandard model $(U, \varepsilon)$ if
  the asymptotic tree space $\mathcal{F}_M$ embeds isometrically into $\mathcal{X}_{0, M} =
  \mathrm{st}({}^*X_\varepsilon)$.
- **Poincaré disk non-vacuity (`isAsymptoticallyLargerThan_poincareDisc_of_isSaturated`)**:
  when `Filter.Germ (U : Filter ι) ℝ` is saturated, `TauCeti.PoincareDisc` based at the origin is
  asymptotically large via the scaling symmetry $\lambda \mapsto 2\lambda$ on $\Lambda$ and
  Theorem 5.1 (`saturated_hyperbolicAsympEquivTreeSpace`).
- **Open conjecture (`ShnirelmanLargeSpaceConjecture`)**: stated strictly as a `Prop` predicate
  asserting largeness of `AreaPreservingDiskDiff` (`AreaPreservingDiskDiff.lean`) and of
  `HamiltonianDiff σ` (`HamiltonianHoferMetric.lean`) for every closed positive-dimensional
  symplectic manifold `(M, σ)`.

## Main declarations

- `Papers.«arxiv-2604.13089».IsAsymptoticallyLargerThan`
- `Papers.«arxiv-2604.13089».isAsymptoticallyLargerThan_poincareDisc_of_isSaturated`
- `Papers.«arxiv-2604.13089».ShnirelmanLargeSpaceConjecture`

## Source correspondence

- `main.tex`, Section 1.7 (`lines 281–285`).
-/

@[expose] public section

open Filter ArchimedeanClass FirstOrder FirstOrder.Language
open scoped Manifold ContDiff

namespace Papers.arxiv_2604_13089

/-! ### Asymptotic Largeness and Non-Vacuity on `TauCeti.PoincareDisc` -/

/-- A pointed pseudometric space $(X, O)$ is **asymptotically large** with respect to an
ultraproduct nonstandard model $(U, \varepsilon)$ (`main.tex:281–282`) if the asymptotic tree
space $\mathcal{F}_M$ embeds isometrically into $\mathcal{X}_{0, M} =
\mathrm{st}({}^*X_\varepsilon)$. -/
def IsAsymptoticallyLargerThan {X : Type*} [PseudoMetricSpace X] (O : X)
    {ι : Type*} (U : Ultrafilter ι) {ε : Filter.Germ (U : Filter ι) ℝ}
    (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) : Prop :=
  ∃ ι_emb : AsymptoticTreeSpace (Filter.Germ (U : Filter ι) ℝ) hε hε_inf →
      AsymptoticSpace U O hε.le,
    Isometry ι_emb

section PoincareLargenessWitness

attribute [local instance] nonstandardRealStructure

private lemma archimedeanClassMk_starExp_eq_zero_of_finite {K : Type*} [LinearOrder K] [Field K]
    [IsOrderedRing K] [NonstandardRealExt K] {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    ArchimedeanClass.mk (NonstandardRealExt.starExp x) = 0 := by
  have hfin : ∀ y : K, 0 ≤ ArchimedeanClass.mk y →
      0 ≤ ArchimedeanClass.mk (NonstandardRealExt.starExp y) := fun y hy ↦ by
    obtain ⟨n, hn⟩ := ArchimedeanClass.exists_int_gt_of_mk_nonneg hy
    have hy_le : y ≤ NonstandardRealExt.toReal (n : ℝ) := by
      rw [map_intCast]
      exact hn.le
    have hbot : NonstandardRealExt.toReal (0 : ℝ) ≤ NonstandardRealExt.starExp y := by
      rw [map_zero]
      exact (NonstandardRealExt.starExp_pos y).le
    have htop : NonstandardRealExt.starExp y ≤ NonstandardRealExt.toReal (Real.exp (n : ℝ)) := by
      rw [← NonstandardRealExt.starExp_toReal]
      exact NonstandardRealExt.starExp_strictMono.monotone hy_le
    exact mk_nonneg_of_le_of_le_of_archimedean NonstandardRealExt.toReal hbot htop
  have hpos := hfin x hx
  have hneg := hfin (-x) (by rwa [mk_neg])
  have hsum : ArchimedeanClass.mk (NonstandardRealExt.starExp x) +
      ArchimedeanClass.mk (NonstandardRealExt.starExp (-x)) = 0 := by
    rw [← ArchimedeanClass.mk_mul, ← NonstandardRealExt.starExp_add, add_neg_cancel,
      NonstandardRealExt.starExp_zero, ArchimedeanClass.mk_one]
  exact le_antisymm ((le_add_of_nonneg_right hneg).trans_eq hsum) hpos

private def doubleArchClass {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    (l : ArchClassGroup K) : ArchClassGroup K :=
  OrderDual.toDual (OrderDual.ofDual l + OrderDual.ofDual l)

private noncomputable def halfArchClass {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (l : ArchClassGroup K) : ArchClassGroup K :=
  if l = ⊥ then ⊥
  else archClassOf (NonstandardRealExt.starExp
    (NonstandardRealExt.starLog |archRep K l| / NonstandardRealExt.toReal 2))

private lemma doubleArchClass_eq_archClassOf_sq {K : Type*} [LinearOrder K] [Field K]
    [IsOrderedRing K] {l : ArchClassGroup K} (hl : l ≠ ⊥) :
    doubleArchClass l = archClassOf (archRep K l * archRep K l) := by
  have hmk : ArchimedeanClass.mk (archRep K l) = OrderDual.ofDual l :=
    congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)
  apply OrderDual.ofDual.injective
  change OrderDual.ofDual l + OrderDual.ofDual l =
    ArchimedeanClass.mk (archRep K l * archRep K l)
  rw [ArchimedeanClass.mk_mul, hmk]

private lemma doubleArchClass_halfArchClass {K : Type*} [LinearOrder K] [Field K]
    [IsOrderedRing K] [NonstandardRealExt K] (l : ArchClassGroup K) :
    doubleArchClass (halfArchClass l) = l := by
  by_cases hl : l = ⊥
  · subst hl
    simp only [halfArchClass, ↓reduceIte]
    apply OrderDual.ofDual.injective
    change (⊤ : ArchimedeanClass K) + (⊤ : ArchimedeanClass K) = ⊤
    simp
  · dsimp [halfArchClass, doubleArchClass]
    rw [ite_eq_right hl]
    set y : K := NonstandardRealExt.starExp
      (NonstandardRealExt.starLog |archRep K l| / NonstandardRealExt.toReal 2)
    have h2eq : NonstandardRealExt.toReal (K := K) 2 = 2 := by
      rw [← Nat.cast_two (R := ℝ), map_natCast, Nat.cast_two]
    have hy_sq : y * y = |archRep K l| := by
      dsimp [y]
      rw [h2eq, ← NonstandardRealExt.starExp_add, add_halves,
        NonstandardRealExt.starExp_starLog (abs_pos.mpr (archRep_ne_zero_of_ne_bot hl))]
    have hmk_sq : ArchimedeanClass.mk y + ArchimedeanClass.mk y =
        ArchimedeanClass.mk |archRep K l| := by
      rw [← ArchimedeanClass.mk_mul, hy_sq]
    apply OrderDual.ofDual.injective
    change ArchimedeanClass.mk y + ArchimedeanClass.mk y = OrderDual.ofDual l
    rw [hmk_sq, ArchimedeanClass.mk_abs]
    exact congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)

private lemma halfArchClass_doubleArchClass {K : Type*} [LinearOrder K] [Field K]
    [IsOrderedRing K] [NonstandardRealExt K] (l : ArchClassGroup K) :
    halfArchClass (doubleArchClass l) = l := by
  by_cases hl : l = ⊥
  · subst hl
    have hbot : doubleArchClass (⊥ : ArchClassGroup K) = ⊥ := by
      apply OrderDual.ofDual.injective
      change (⊤ : ArchimedeanClass K) + (⊤ : ArchimedeanClass K) = ⊤
      simp
    rw [hbot]; simp [halfArchClass]
  · have hdbl_ne : doubleArchClass l ≠ ⊥ := by
      rw [doubleArchClass_eq_archClassOf_sq hl]
      exact mt archClassOf_eq_bot_iff.mp
        (mul_ne_zero (archRep_ne_zero_of_ne_bot hl) (archRep_ne_zero_of_ne_bot hl))
    have hrep_dbl : archRep K (doubleArchClass l) ≠ 0 := archRep_ne_zero_of_ne_bot hdbl_ne
    have hsq_pos : 0 < archRep K l * archRep K l :=
      mul_self_pos.mpr (archRep_ne_zero_of_ne_bot hl)
    have hmk_eq : ArchimedeanClass.mk |archRep K (doubleArchClass l)| =
        ArchimedeanClass.mk (archRep K l * archRep K l) := by
      rw [ArchimedeanClass.mk_abs]
      have h1 := congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hdbl_ne)
      change OrderDual.ofDual (archClassOf (archRep K (doubleArchClass l))) =
        OrderDual.ofDual (archClassOf (archRep K l * archRep K l))
      rw [h1, doubleArchClass_eq_archClassOf_sq hl]
    have hfin := NonstandardRealExt.archimedeanClassMk_starLog_sub_nonneg
      (abs_pos.mpr hrep_dbl) hsq_pos hmk_eq
    have h2eq : NonstandardRealExt.toReal (K := K) 2 = 2 := by
      rw [← Nat.cast_two (R := ℝ), map_natCast, Nat.cast_two]
    have hlog_sq : NonstandardRealExt.starLog (archRep K l * archRep K l) =
        NonstandardRealExt.toReal 2 * NonstandardRealExt.starLog |archRep K l| := by
      rw [show archRep K l * archRep K l = |archRep K l| * |archRep K l| by
          rw [← sq, ← sq_abs, sq],
        NonstandardRealExt.starLog_mul (abs_pos.mpr (archRep_ne_zero_of_ne_bot hl))
          (abs_pos.mpr (archRep_ne_zero_of_ne_bot hl)),
        h2eq, two_mul]
    have h2pos : (0 : K) < NonstandardRealExt.toReal 2 := by
      rw [h2eq]
      exact zero_lt_two
    have hdiff_half_fin : 0 ≤ ArchimedeanClass.mk
        (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| / NonstandardRealExt.toReal 2 -
          NonstandardRealExt.starLog |archRep K l|) := by
      have hsub :
          NonstandardRealExt.starLog |archRep K (doubleArchClass l)| / NonstandardRealExt.toReal 2 -
            NonstandardRealExt.starLog |archRep K l| =
          (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
            NonstandardRealExt.starLog (archRep K l * archRep K l)) /
            NonstandardRealExt.toReal 2 := by
        rw [hlog_sq, sub_div, mul_div_cancel_left₀ _ h2pos.ne']
      rw [hsub, div_eq_mul_inv, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_inv]
      have h2mk : ArchimedeanClass.mk (NonstandardRealExt.toReal (K := K) 2) = 0 :=
        ArchimedeanClass.mk_map_of_archimedean' NonstandardRealExt.toReal (by norm_num)
      rwa [h2mk, neg_zero, add_zero]
    have hratio : ArchimedeanClass.mk (NonstandardRealExt.starExp (NonstandardRealExt.starLog
        |archRep K (doubleArchClass l)| / NonstandardRealExt.toReal 2)) =
        ArchimedeanClass.mk |archRep K l| := by
      have hexp_eq :
          NonstandardRealExt.starExp
              (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| /
                NonstandardRealExt.toReal 2) =
            |archRep K l| * NonstandardRealExt.starExp
              (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| /
                NonstandardRealExt.toReal 2 - NonstandardRealExt.starLog |archRep K l|) := by
        rw [← NonstandardRealExt.starExp_starLog (abs_pos.mpr (archRep_ne_zero_of_ne_bot hl)),
          ← NonstandardRealExt.starExp_add, NonstandardRealExt.starExp_starLog
            (abs_pos.mpr (archRep_ne_zero_of_ne_bot hl)), add_sub_cancel]
      rw [hexp_eq, ArchimedeanClass.mk_mul,
        archimedeanClassMk_starExp_eq_zero_of_finite hdiff_half_fin, add_zero]
    dsimp [halfArchClass]
    rw [ite_eq_right hdbl_ne]
    apply OrderDual.ofDual.injective
    change ArchimedeanClass.mk _ = OrderDual.ofDual l
    rw [hratio, ArchimedeanClass.mk_abs]
    exact congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)

private lemma doubleArchClass_lt_iff {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {l₁ l₂ : ArchClassGroup K} :
    doubleArchClass l₁ < doubleArchClass l₂ ↔ l₁ < l₂ := by
  have hmono : ∀ a b : ArchClassGroup K, a ≤ b → doubleArchClass a ≤ doubleArchClass b := by
    intro a b hab
    change OrderDual.ofDual b + OrderDual.ofDual b ≤ OrderDual.ofDual a + OrderDual.ofDual a
    exact add_le_add (OrderDual.ofDual_le_ofDual.mpr hab) (OrderDual.ofDual_le_ofDual.mpr hab)
  have hinj : Function.Injective (doubleArchClass (K := K)) :=
    Function.LeftInverse.injective halfArchClass_doubleArchClass
  exact (StrictMono.lt_iff_lt (fun a b h ↦ lt_of_le_of_ne (hmono a b h.le)
    (fun heq ↦ h.ne (hinj heq))))

private lemma doubleArchClass_one {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] :
    doubleArchClass (archClassOne K) = archClassOne K := by
  apply OrderDual.ofDual.injective
  change (0 : ArchimedeanClass K) + 0 = 0
  exact add_zero 0

private lemma doubleArchClass_bot {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] :
    doubleArchClass (⊥ : ArchClassGroup K) = ⊥ := by
  apply OrderDual.ofDual.injective
  change (⊤ : ArchimedeanClass K) + ⊤ = ⊤
  simp

private lemma heightOfClass_doubleArchClass {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    {l : ArchClassGroup K} (hl : l ≠ ⊥) :
    (0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) ↔
      0 ≤ ArchimedeanClass.mk
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)|)) ∧
    heightOfClass K (ε / 2) (doubleArchClass l) = heightOfClass K ε l := by
  have hε2_pos : 0 < ε / 2 := half_pos hε_pos
  have hε2_inf : 0 < ArchimedeanClass.mk (ε / 2) := by
    rw [div_eq_mul_inv, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_inv]
    have h2 : ArchimedeanClass.mk (2 : K) = 0 := by
      have h2eq : (2 : K) = NonstandardRealExt.toReal 2 := by
        rw [← Nat.cast_two (R := ℝ), map_natCast, Nat.cast_two]
      rw [h2eq]
      exact ArchimedeanClass.mk_map_of_archimedean' NonstandardRealExt.toReal (by norm_num)
    rwa [h2, neg_zero, add_zero]
  have hdbl_ne : doubleArchClass l ≠ ⊥ := by
    intro h0
    have h1 := congrArg halfArchClass h0
    rw [halfArchClass_doubleArchClass] at h1
    exact hl (h1.trans (by simp [halfArchClass]))
  have hrep_l : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl
  have hrep_dbl : archRep K (doubleArchClass l) ≠ 0 := archRep_ne_zero_of_ne_bot hdbl_ne
  have hmk_eq : ArchimedeanClass.mk |archRep K (doubleArchClass l)| =
      ArchimedeanClass.mk |archRep K l * archRep K l| := by
    rw [ArchimedeanClass.mk_abs, ArchimedeanClass.mk_abs]
    have h1 := congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hdbl_ne)
    change OrderDual.ofDual (archClassOf (archRep K (doubleArchClass l))) =
      OrderDual.ofDual (archClassOf (archRep K l * archRep K l))
    rw [h1, doubleArchClass_eq_archClassOf_sq hl]
  have hdiff_fin : 0 ≤ ArchimedeanClass.mk
      (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
        NonstandardRealExt.starLog |archRep K l * archRep K l|) :=
    NonstandardRealExt.archimedeanClassMk_starLog_sub_nonneg
      (abs_pos.mpr hrep_dbl) (abs_pos.mpr (mul_ne_zero hrep_l hrep_l)) hmk_eq
  have heps_diff_fin : 0 ≤ ArchimedeanClass.mk
      (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|)) := by
    have hfac : -(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|) =
        (-(ε / 2)) * (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
          NonstandardRealExt.starLog |archRep K l * archRep K l|) := by ring
    rw [hfac, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_neg]
    exact add_nonneg hε2_inf.le hdiff_fin
  have heps_diff_zero : stdPart
      (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|)) = 0 := by
    apply ArchimedeanClass.stdPart_eq_zero.mpr
    have hfac : -(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|) =
        (-(ε / 2)) * (NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
          NonstandardRealExt.starLog |archRep K l * archRep K l|) := by ring
    rw [hfac, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_neg]
    exact (add_pos_of_pos_of_nonneg hε2_inf hdiff_fin).ne'
  have hlog_sq : -(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l| =
      -ε * NonstandardRealExt.starLog |archRep K l| := by
    rw [abs_mul, NonstandardRealExt.starLog_mul (abs_pos.mpr hrep_l) (abs_pos.mpr hrep_l)]
    ring
  have hfin_iff : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) ↔
      0 ≤ ArchimedeanClass.mk
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)|) := by
    rw [← hlog_sq]
    constructor
    · intro h1
      have hsum : -(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| =
          (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
            (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|)) +
          (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|) := by ring
      rw [hsum]
      exact le_trans (le_min heps_diff_fin h1) (ArchimedeanClass.min_le_mk_add _ _)
    · intro h2
      have hsum : -(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l| =
          -(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
          (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)| -
            (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|)) := by ring
      rw [hsum, sub_eq_add_neg]
      exact le_trans (le_min h2 (by rwa [ArchimedeanClass.mk_neg]))
        (ArchimedeanClass.min_le_mk_add _ _)
  refine ⟨hfin_iff, ?_⟩
  by_cases hfin1 : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|)
  · have hfin2 := hfin_iff.mp hfin1
    have hfin_sq : 0 ≤ ArchimedeanClass.mk
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K l * archRep K l|) := by
      rwa [hlog_sq]
    have hsub := stdPart_sub hfin2 hfin_sq
    rw [heps_diff_zero, hlog_sq] at hsub
    exact sub_eq_zero.mp hsub.symm
  · have hfin2 : ¬ 0 ≤ ArchimedeanClass.mk
        (-(ε / 2) * NonstandardRealExt.starLog |archRep K (doubleArchClass l)|) := by
      rwa [← hfin_iff]
    rw [heightOfClass_def, ArchimedeanClass.stdPart_eq_zero.mpr (lt_of_not_ge hfin2).ne,
      heightOfClass_def, ArchimedeanClass.stdPart_eq_zero.mpr (lt_of_not_ge hfin1).ne]

private noncomputable def doubleFunctionData {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f : AsymptoticFunctionData K ε) : AsymptoticFunctionData K (ε / 2) where
  lowerClass := doubleArchClass f.lowerClass
  bot_lt_lowerClass :=
    doubleArchClass_bot (K := K) ▸ doubleArchClass_lt_iff.mpr f.bot_lt_lowerClass
  lowerClass_le_one := doubleArchClass_one (K := K) ▸
    (StrictMono.le_iff_le (fun _ _ h ↦ doubleArchClass_lt_iff.mpr h)).mpr f.lowerClass_le_one
  finite_height := (heightOfClass_doubleArchClass hε_pos hε_inf f.bot_lt_lowerClass.ne').1.mp
    f.finite_height
  leadingAngle := f.leadingAngle
  coeff l' := f.coeff (halfArchClass l')
  coeff_eq_zero_of_lt l' hl' := by
    apply f.coeff_eq_zero_of_lt
    rw [← doubleArchClass_lt_iff, doubleArchClass_halfArchClass]
    exact hl'
  coeff_eq_zero_of_ge l' hl' := by
    apply f.coeff_eq_zero_of_ge
    by_contra hlt
    push Not at hlt
    have h1 := doubleArchClass_lt_iff.mpr hlt
    rw [doubleArchClass_halfArchClass, doubleArchClass_one] at h1
    exact (not_le_of_gt h1) hl'
  support_wellFounded := by
    refine Subrelation.wf
      (r := InvImage (fun x y : {l : ArchClassGroup K // f.coeff l ≠ 0} ↦ y.1 < x.1)
        (fun a : {l' : ArchClassGroup K // f.coeff (halfArchClass l') ≠ 0} ↦
          ⟨halfArchClass a.1, a.2⟩))
      (fun {a b} hab ↦ by
        change halfArchClass b.1 < halfArchClass a.1
        rw [← doubleArchClass_lt_iff, doubleArchClass_halfArchClass, doubleArchClass_halfArchClass]
        exact hab)
      (InvImage.wf _ f.support_wellFounded)
  card_support_lt := by
    have hinj : Function.Injective
        (fun a : {l' : ArchClassGroup K // f.coeff (halfArchClass l') ≠ 0} ↦
          (⟨halfArchClass a.1, a.2⟩ : {l : ArchClassGroup K // f.coeff l ≠ 0})) := by
      intro a b hab
      ext1
      have h1 := congrArg
        (fun x : {l : ArchClassGroup K // f.coeff l ≠ 0} ↦ doubleArchClass x.1) hab
      simpa [doubleArchClass_halfArchClass] using h1
    exact (Cardinal.mk_le_of_injective hinj).trans_lt f.card_support_lt

/-- **Poincaré disk non-vacuity for `IsAsymptoticallyLargerThan`**: whenever the ultraproduct
field `K = Filter.Germ (U : Filter ι) ℝ` is saturated, `TauCeti.PoincareDisc` based at the
origin is asymptotically larger than `(U, ε)` for every positive infinitesimal `ε`. -/
theorem isAsymptoticallyLargerThan_poincareDisc_of_isSaturated {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (hsat : nonstandardRealLanguage.IsSaturated (Filter.Germ (U : Filter ι) ℝ)) :
    IsAsymptoticallyLargerThan (Complex.UnitDisc.toPoincare 0) U hε hε_inf := by
  let K := Filter.Germ (U : Filter ι) ℝ
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε2_inf : 0 < ArchimedeanClass.mk (ε / 2) := by
    rw [div_eq_mul_inv, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_inv]
    have h2 : ArchimedeanClass.mk (2 : K) = 0 := by
      have h2eq : (2 : K) = NonstandardRealExt.toReal 2 := by
        rw [← Nat.cast_two (R := ℝ), map_natCast, Nat.cast_two]
      rw [h2eq]
      exact ArchimedeanClass.mk_map_of_archimedean' NonstandardRealExt.toReal (by norm_num)
    rwa [h2, neg_zero, add_zero]
  have hbranch : ∀ f₁ f₂ : AsymptoticFunctionData K ε,
      treeBranchHeight K (ε / 2) (doubleFunctionData hε hε_inf f₁)
        (doubleFunctionData hε hε_inf f₂) =
      treeBranchHeight K ε f₁ f₂ := by
    intro f₁ f₂
    rw [treeBranchHeight_def, treeBranchHeight_def]
    by_cases hang : f₁.leadingAngle ≠ f₂.leadingAngle
    · have hang' : (doubleFunctionData hε hε_inf f₁).leadingAngle ≠
          (doubleFunctionData hε hε_inf f₂).leadingAngle := hang
      rw [ite_eq_left hang', ite_eq_left hang]
    · have hang' : ¬ (doubleFunctionData hε hε_inf f₁).leadingAngle ≠
          (doubleFunctionData hε hε_inf f₂).leadingAngle := hang
      rw [ite_eq_right hang', ite_eq_right hang]
      congr 1
      ext h
      dsimp only [Set.mem_ofPred_eq, doubleFunctionData]
      rw [(heightOfClass_doubleArchClass hε hε_inf f₁.bot_lt_lowerClass.ne').2,
        (heightOfClass_doubleArchClass hε hε_inf f₂.bot_lt_lowerClass.ne').2]
      refine ⟨fun ⟨hh0, hhmin, hfor⟩ ↦ ⟨hh0, hhmin, fun l hl1 hfin hlh ↦ ?_⟩,
        fun ⟨hh0, hhmin, hfor⟩ ↦ ⟨hh0, hhmin, fun l' hl'1 hfin' hl'h ↦ ?_⟩⟩
      · rcases eq_or_ne l ⊥ with rfl | hl_bot
        · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
            f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
        · have hhd := heightOfClass_doubleArchClass hε hε_inf hl_bot
          have hd_le : doubleArchClass l ≤ archClassOne K := by
            by_contra hlt
            push Not at hlt
            rw [← doubleArchClass_one] at hlt
            exact (not_le_of_gt (doubleArchClass_lt_iff.mp hlt)) hl1
          have hceq := hfor (doubleArchClass l) hd_le (hhd.1.mp hfin) (hhd.2.symm ▸ hlh)
          simpa [halfArchClass_doubleArchClass] using hceq
      · rcases eq_or_ne l' ⊥ with rfl | hl'_bot
        · have hbot : halfArchClass (⊥ : ArchClassGroup K) = ⊥ := by simp [halfArchClass]
          rw [hbot, f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
            f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
        · set l := halfArchClass l'
          have hl_bot : l ≠ ⊥ := by
            intro h0
            have h1 := congrArg doubleArchClass h0
            rw [doubleArchClass_halfArchClass, doubleArchClass_bot] at h1
            exact hl'_bot h1
          have hhd := heightOfClass_doubleArchClass hε hε_inf hl_bot
          rw [doubleArchClass_halfArchClass] at hhd
          have hl_le : l ≤ archClassOne K := by
            by_contra hlt
            push Not at hlt
            have h1 := doubleArchClass_lt_iff.mpr hlt
            rw [doubleArchClass_halfArchClass, doubleArchClass_one] at h1
            exact (not_le_of_gt h1) hl'1
          exact hfor l hl_le (hhd.1.mpr hfin') (hhd.2 ▸ hl'h)
  let doubleTree : AsymptoticTreeSpace K hε hε_inf → AsymptoticTreeSpace K hε2 hε2_inf :=
    @SeparationQuotient.lift (AsymptoticFunctionData K ε) _
      (pseudoMetricSpaceAsymptoticFunctionData K hε hε_inf).toUniformSpace.toTopologicalSpace
      (fun f ↦ AsymptoticTreeSpace.mk K hε2 hε2_inf (doubleFunctionData hε hε_inf f))
      (fun f₁ f₂ h ↦ by
        rw [← dist_eq_zero, AsymptoticTreeSpace.dist_mk, treePseudoDist_def]
        have hd0 : treePseudoDist K ε f₁ f₂ = 0 := by
          have := @SeparationQuotient.dist_mk (AsymptoticFunctionData K ε)
            (pseudoMetricSpaceAsymptoticFunctionData K hε hε_inf) f₁ f₂
          have hmk := (@SeparationQuotient.mk_eq_mk (AsymptoticFunctionData K ε)
            (pseudoMetricSpaceAsymptoticFunctionData K hε hε_inf).toUniformSpace.toTopologicalSpace
            f₁ f₂).mpr h
          rw [hmk, dist_self] at this
          exact this.symm
        rw [hbranch]
        dsimp only [doubleFunctionData]
        rw [(heightOfClass_doubleArchClass hε hε_inf f₁.bot_lt_lowerClass.ne').2,
          (heightOfClass_doubleArchClass hε hε_inf f₂.bot_lt_lowerClass.ne').2]
        exact hd0)
  have hdouble_isom : Isometry doubleTree := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    obtain ⟨f₁, rfl⟩ := @SeparationQuotient.surjective_mk (AsymptoticFunctionData K ε)
      (pseudoMetricSpaceAsymptoticFunctionData K hε hε_inf).toUniformSpace.toTopologicalSpace a
    obtain ⟨f₂, rfl⟩ := @SeparationQuotient.surjective_mk (AsymptoticFunctionData K ε)
      (pseudoMetricSpaceAsymptoticFunctionData K hε hε_inf).toUniformSpace.toTopologicalSpace b
    change dist (AsymptoticTreeSpace.mk K hε2 hε2_inf (doubleFunctionData hε hε_inf f₁))
        (AsymptoticTreeSpace.mk K hε2 hε2_inf (doubleFunctionData hε hε_inf f₂)) =
      dist (AsymptoticTreeSpace.mk K hε hε_inf f₁) (AsymptoticTreeSpace.mk K hε hε_inf f₂)
    rw [AsymptoticTreeSpace.dist_mk, AsymptoticTreeSpace.dist_mk,
      treePseudoDist_def, treePseudoDist_def, hbranch]
    dsimp only [doubleFunctionData]
    rw [(heightOfClass_doubleArchClass hε hε_inf f₁.bot_lt_lowerClass.ne').2,
      (heightOfClass_doubleArchClass hε hε_inf f₂.bot_lt_lowerClass.ne').2]
  let toPoincareGal (x : HyperbolicFiniteGalaxy K (ε / 2)) :
      FiniteGalaxy U (Complex.UnitDisc.toPoincare 0) ε :=
    ⟨Filter.Germ.map₂ poincarePolarPoint x.1.1.1 x.1.1.2.1, by
      have hdist_eq :
          rescaledStarDist U ε (↑(Complex.UnitDisc.toPoincare 0))
              (Filter.Germ.map₂ poincarePolarPoint x.1.1.1 x.1.1.2.1) =
            (ε / 2) * x.1.1.1 := by
        rw [rescaledStarDist_def, starDist_def]
        have hhalf :
            starDist U (↑(Complex.UnitDisc.toPoincare 0))
                (Filter.Germ.map₂ poincarePolarPoint x.1.1.1 x.1.1.2.1) =
              x.1.1.1 / 2 := by
          rw [starDist_def]
          have hρ := x.1.2
          revert hρ
          refine Filter.Germ.inductionOn x.1.1.1 fun fρ ↦
            Filter.Germ.inductionOn x.1.1.2.1 fun fφ hρ ↦ ?_
          refine Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_le.mp hρ).mono fun i hri ↦ ?_)
          change dist (Complex.UnitDisc.toPoincare 0) (poincarePolarPoint (fρ i) (fφ i)) =
            fρ i / 2
          have h2 := two_mul_dist_poincarePolarPoint_origin_of_nonneg hri (fφ i)
          rw [dist_comm]
          linarith
        change ε * starDist U (↑(Complex.UnitDisc.toPoincare 0))
            (Filter.Germ.map₂ poincarePolarPoint x.1.1.1 x.1.1.2.1) =
          (ε / 2) * x.1.1.1
        rw [hhalf]
        ring
      rw [hdist_eq]
      exact x.2⟩
  let hypToPoincareAsymp : HyperbolicAsympSpace K hε2 hε2_inf →
      AsymptoticSpace U (Complex.UnitDisc.toPoincare 0) hε.le :=
    @SeparationQuotient.lift (HyperbolicFiniteGalaxy K (ε / 2)) _
      (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε2 hε2_inf).toUniformSpace.toTopologicalSpace
      (fun x ↦ AsymptoticSpace.mk U hε.le (toPoincareGal x))
      (fun x₁ x₂ h ↦ by
        rw [← dist_eq_zero, AsymptoticSpace.dist_mk, rescaledStarDist_def]
        have hmul :
            ε * starDist U (toPoincareGal x₁).1 (toPoincareGal x₂).1 =
              (ε / 2) * (2 * starDist U (toPoincareGal x₁).1 (toPoincareGal x₂).1) := by ring
        rw [hmul, hyperbolicAsympDist_eq_poincareDisc_stdPart U hε2 hε2_inf x₁ x₂]
        have hd0 := @SeparationQuotient.dist_mk (HyperbolicFiniteGalaxy K (ε / 2))
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε2 hε2_inf) x₁ x₂
        have hmk := (@SeparationQuotient.mk_eq_mk (HyperbolicFiniteGalaxy K (ε / 2))
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε2 hε2_inf).toUniformSpace.toTopologicalSpace
          x₁ x₂).mpr h
        rw [hmk, dist_self] at hd0
        exact hd0.symm)
  have hhyp_isom : Isometry hypToPoincareAsymp := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    obtain ⟨x₁, rfl⟩ := @SeparationQuotient.surjective_mk (HyperbolicFiniteGalaxy K (ε / 2))
      (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε2 hε2_inf).toUniformSpace.toTopologicalSpace a
    obtain ⟨x₂, rfl⟩ := @SeparationQuotient.surjective_mk (HyperbolicFiniteGalaxy K (ε / 2))
      (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε2 hε2_inf).toUniformSpace.toTopologicalSpace b
    change dist (AsymptoticSpace.mk U hε.le (toPoincareGal x₁))
        (AsymptoticSpace.mk U hε.le (toPoincareGal x₂)) =
      dist (HyperbolicAsympSpace.mk K hε2 hε2_inf x₁)
        (HyperbolicAsympSpace.mk K hε2 hε2_inf x₂)
    rw [AsymptoticSpace.dist_mk, HyperbolicAsympSpace.dist_mk, rescaledStarDist_def]
    have hmul :
        ε * starDist U (toPoincareGal x₁).1 (toPoincareGal x₂).1 =
          (ε / 2) * (2 * starDist U (toPoincareGal x₁).1 (toPoincareGal x₂).1) := by ring
    rw [hmul, hyperbolicAsympDist_eq_poincareDisc_stdPart U hε2 hε2_inf x₁ x₂]
  let satEquiv := saturated_hyperbolicAsympEquivTreeSpace K hsat hε2 hε2_inf
  refine ⟨fun t ↦ hypToPoincareAsymp (satEquiv.symm (doubleTree t)), ?_⟩
  exact hhyp_isom.comp (satEquiv.symm.isometry.comp hdouble_isom)

end PoincareLargenessWitness

/-! ### Shnirelman's Large Space Conjecture -/

universe u₁ u₂ u₃

/-- **Shnirelman's Large Space Conjecture** (`main.tex:283–284`): with respect to an ultraproduct
nonstandard model `(U, ε)`, both:
1. the group `AreaPreservingDiskDiff` of smooth area-preserving diffeomorphisms of the closed unit
   $2$-disc equipped with its intrinsic $L^2$-metric, and
2. the group `HamiltonianDiff σ` of Hamiltonian diffeomorphisms of any closed positive-dimensional
   symplectic manifold `(M, σ)` equipped with the Hofer pseudometric,
are large metric spaces (their asymptotic spaces contain an isometric copy of $\mathcal{F}_M$). -/
def ShnirelmanLargeSpaceConjecture {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) : Prop :=
  IsAsymptoticallyLargerThan (1 : AreaPreservingDiskDiff) U hε hε_inf ∧
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [Nonempty M]
      [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) [Fact σ.IsSymplectic],
      0 < Module.finrank ℝ E →
        IsAsymptoticallyLargerThan (HamiltonianDiff.one σ) U hε hε_inf

end Papers.arxiv_2604_13089
