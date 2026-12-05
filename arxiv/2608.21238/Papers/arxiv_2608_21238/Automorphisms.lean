module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Transvection
public import Papers.arxiv_2608_21238.Automorphisms.DomainWalls
public import Papers.arxiv_2608_21238.Automorphisms.BoxLifts
public import Papers.arxiv_2608_21238.Automorphisms.WeylAndRoots

/-!
# Domain-Wall Automorphisms $\mu_s, \mu_{t,\mathbf{n}}$, Weyl Reflections, and Flux Monodromies

Formalizes Sections 4.4, 5.1–5.2, 5.5, and Appendix C of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under standard Lean axioms,
organized across `DomainWalls`, `BoxLifts`, `WeylAndRoots`, and this module:

- `Papers.arxiv_2608_21238.Automorphisms.DomainWalls`: even binary octets $\mathcal{S}$ and
  domain-wall automorphisms $\mu_s, \mu_{t,\mathbf{n}}, \mu_{t,n}$.
- `Papers.arxiv_2608_21238.Automorphisms.BoxLifts`: box-graph lift classifications and Kähler
  form equivariance.
- `Papers.arxiv_2608_21238.Automorphisms.WeylAndRoots`: Weyl reflections $w_\alpha$, root sets
  $R_\pm \subset \Lambda_{E_8}$ vs. $R_\pm^{\mathrm{aff}} \subset E^\perp$, and
  $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$.
- This module: Appendix C unique factorization $w_{\alpha_+(\mathbf{n})} =
  \mu_{t,\mathbf{n}} \mu_s \mu_{t,\mathbf{n}}$, basis-column stacking composition `wallComp`,
  and the Eichler-transvection realization of the monodromy $\mathcal{M}[\mathcal{F}]$
  (`fluxMonodromy`).

## Main declarations

- `Papers.arxiv_2608_21238.weylReflection_eq_muTVec_muS_muTVec`
- `Papers.arxiv_2608_21238.wallComp`, `wallProd`, `fluxMonodromy`
- `Papers.arxiv_2608_21238.wallComp_weylReflection_muTN_four_sq`,
  `wallComp_muTN_four_weylReflection_sq`

## Source correspondence

- `G2-SCFT.tex` `\label{eq:fluxformula_alpha}`, `\label{eq: unique way to rewrite Weyl}`
  (Section 5.5)
- `G2-SCFT.tex` `\label{eq: very general mutn def}` (Appendix C)

## Formalization notes

- See `Papers.arxiv_2608_21238.Automorphisms.BoxLifts` for Section 4.4 (`item3Counterexample`).
- See `Papers.arxiv_2608_21238.Automorphisms.WeylAndRoots` for Sections 4.1 and 5.5.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

attribute [local simp]
  dp9Isom_one_carrierEquiv dp9Isom_mul_carrierEquiv dp9Isom_inv_carrierEquiv

/-- Unique factorization $w_{\alpha_+(\mathbf{n})} = \mu_{t,\mathbf{n}} \mu_s \mu_{t,\mathbf{n}}$
for $\mathbf{n} \in \mathcal{S}$: $\mathbf{n}$ is the unique octet in $\mathcal{S}$ with this
conjugation identity. -/
theorem weylReflection_eq_muTVec_muS_muTVec (v : evenBitVectors) :
    weylReflection (affineRootPlusOfVec v)
        (integralNorm_of_mem_affineRootPlus (affineRootPlusOfVec_mem v)) =
        muTVec v * muS * muTVec v ∧
      ∀ u : evenBitVectors,
        muTVec u * muS * muTVec u = muTVec v * muS * muTVec v → u = v := by
  have hconj :
      muTVec v * muS * muTVec v =
        weylReflection (affineRootPlusOfVec v)
          (integralNorm_of_mem_affineRootPlus (affineRootPlusOfVec_mem v)) := by
    have hinv : (muTVec v)⁻¹ = muTVec v := inv_eq_of_mul_eq_one_right (muTVec_mul_self v)
    have hc := weylReflection_conj (muTVec v) (e8SimpleRoot 0)
      (by rw [IntegralLattice.integralNorm_apply, integralForm_e8SimpleRoot]; decide)
    rw [weylReflection_e8SimpleRoot_zero_eq_muS, hinv] at hc
    rw [hc]
    have himg : (muTVec v).carrierEquiv (e8SimpleRoot 0) = affineRootPlusOfVec v := by
      change (muTVec v).carrierEquiv (rulingSection - rulingFiber) = affineRootPlusOfVec v
      rw [map_sub, muTVec_carrierEquiv_rulingSection, muTVec_carrierEquiv_rulingFiber,
        affineRootPlusOfVec_apply, sub_smul, one_smul]
      abel
    apply dp9Isom_ext; intro x; simp [himg]
  refine ⟨hconj.symm, fun u hu ↦ ?_⟩
  have hact : ∀ w : evenBitVectors,
      (muTVec w * muS * muTVec w).carrierEquiv rulingFiber =
        rulingFiber + affineRootPlusOfVec w := by
    intro w
    simp only [dp9Isom_mul_carrierEquiv]
    rw [muTVec_carrierEquiv_rulingFiber, muS_carrierEquiv_rulingFiber,
      muTVec_carrierEquiv_rulingSection, affineRootPlusOfVec_apply, sub_smul, one_smul]
    abel
  have heq : rulingFiber + affineRootPlusOfVec u = rulingFiber + affineRootPlusOfVec v := by
    rw [← hact u, ← hact v, hu]
  exact affineRootPlusEquiv.injective
    (Subtype.ext (by rw [coe_affineRootPlusEquiv, coe_affineRootPlusEquiv]
                     exact add_left_cancel heq))

/-! ### 4. Basis-Column Stacking Composition and Eichler Flux Monodromies -/

/-- Left-to-right domain-wall stacking composition: stacking $\mu_1$ followed by $\mu_2$ acts on
classes as $(\mu_1 \mu_2)(x) = \mu_2(\mu_1(x))$. -/
noncomputable def wallComp (f g : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  g * f

@[simp]
theorem wallComp_carrierEquiv_apply (f g : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (x : dp9Lattice) :
    (wallComp f g).carrierEquiv x = g.carrierEquiv (f.carrierEquiv x) := by
  simp [wallComp]

/-- Ordered product $\mu_1 \cdots \mu_k$ of a list of stacked domain walls under `wallComp`. -/
noncomputable def wallProd :
    List (IntegralLattice.Isometry dp9Lattice dp9Lattice) →
      IntegralLattice.Isometry dp9Lattice dp9Lattice
  | [] => 1
  | [f] => f
  | f :: g :: fs => wallComp f (wallProd (g :: fs))

/-- Every vector in $E^\perp$ (`affineE8Submodule`) has even norm in $I_{1,9}$ and therefore
belongs to `dp9Lattice.evenOrthogonal ellipticFiber`. -/
theorem mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 {w : dp9Lattice}
    (hw : w ∈ affineE8Submodule) :
    w ∈ dp9Lattice.evenOrthogonal ellipticFiber := by
  rw [IntegralLattice.mem_evenOrthogonal_iff]
  have hEw : dp9Lattice.integralForm ellipticFiber w = 0 := by
    rw [dp9Lattice.isSymm_integralForm.eq, (mem_affineE8Submodule_iff w).mp hw]
  refine ⟨hEw, ?_⟩
  rw [mem_affineE8Submodule_iff, dp9Lattice_integralForm_apply] at hw
  simp only [dp9Coord_ellipticFiber, Fin.sum_univ_eight, Fin.natAdd] at hw
  norm_num at hw
  rw [dp9Lattice_integralNorm_apply]
  simp only [Fin.sum_univ_eight, Fin.natAdd]; norm_num
  have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a ↦ by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 - k, by ring⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
  obtain ⟨k0, hk0⟩ := hpar (dp9Coord w 2)
  obtain ⟨k1, hk1⟩ := hpar (dp9Coord w 3)
  obtain ⟨k2, hk2⟩ := hpar (dp9Coord w 4)
  obtain ⟨k3, hk3⟩ := hpar (dp9Coord w 5)
  obtain ⟨k4, hk4⟩ := hpar (dp9Coord w 6)
  obtain ⟨k5, hk5⟩ := hpar (dp9Coord w 7)
  obtain ⟨k6, hk6⟩ := hpar (dp9Coord w 8)
  obtain ⟨k7, hk7⟩ := hpar (dp9Coord w 9)
  refine ⟨dp9Coord w 0 * dp9Coord w 1 + (dp9Coord w 0 + dp9Coord w 1) -
    (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7), ?_⟩
  linarith

/-- The monodromy isometry $\mathcal{M}[2\gamma] \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$ for
$\mathcal{F} = 2\gamma$ with $\gamma \in E^\perp$, defined canonically as the Eichler transvection
along $u = E$ and $w = -\gamma$. -/
noncomputable def fluxMonodromy (g : dp9Lattice) (hg : g ∈ affineE8Submodule) :
    IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  IntegralLattice.eichlerTransvection integralNorm_ellipticFiber
    ⟨-g, mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 (affineE8Submodule.neg_mem hg)⟩

/-- Explicit action of `fluxMonodromy g hg` ($\mathcal{F} = 2g$) on $\Gamma \in I_{1,9}$:
$\mathcal{M}[2g](\Gamma) = \Gamma + (g \cdot \Gamma) E - (E \cdot \Gamma) g
- \frac{1}{2} g^2 (E \cdot \Gamma) E$. -/
theorem fluxMonodromy_carrierEquiv_apply (g : dp9Lattice) (hg : g ∈ affineE8Submodule)
    (x : dp9Lattice) :
    (fluxMonodromy g hg).carrierEquiv x =
      x + dp9Lattice.integralForm g x • ellipticFiber -
        dp9Lattice.integralForm ellipticFiber x • g -
        (dp9Lattice.integralNorm g / 2 * dp9Lattice.integralForm ellipticFiber x) •
          ellipticFiber := by
  rw [fluxMonodromy, IntegralLattice.eichlerTransvection_carrierEquiv_apply]
  simp only [map_neg, IntegralLattice.integralNorm_neg,
    dp9Lattice.isSymm_integralForm.eq x ellipticFiber,
    dp9Lattice.isSymm_integralForm.eq x g, smul_neg, neg_smul]
  abel

/-- Invariance of $\mathcal{M}[2\gamma]$ under shifting $\gamma \mapsto \gamma + k E$, ensuring
that $R_+^{\mathrm{aff}}$ and $R_+$ define identical monodromies modulo $\mathbb{Z} E$. -/
theorem fluxMonodromy_add_zsmul_ellipticFiber (g : dp9Lattice) (hg : g ∈ affineE8Submodule)
    (k : ℤ) :
    fluxMonodromy (g + k • ellipticFiber)
      (affineE8Submodule.add_mem hg
        (affineE8Submodule.smul_mem k (by simp [mem_affineE8Submodule_iff]))) =
      fluxMonodromy g hg := by
  have hg' : g + k • ellipticFiber ∈ affineE8Submodule :=
    affineE8Submodule.add_mem hg
      (affineE8Submodule.smul_mem k (by simp [mem_affineE8Submodule_iff]))
  rw [fluxMonodromy, fluxMonodromy]
  have hsub :
      (⟨-(g + k • ellipticFiber),
        mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 (affineE8Submodule.neg_mem hg')⟩ :
          dp9Lattice.evenOrthogonal ellipticFiber) =
        ⟨-g, mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 (affineE8Submodule.neg_mem hg)⟩ +
          ⟨(-k) • ellipticFiber,
            IntegralLattice.zsmul_mem_evenOrthogonal integralNorm_ellipticFiber (-k)⟩ := by
    ext1; simp [neg_add_rev, neg_smul, add_comm]
  rw [hsub, IntegralLattice.eichlerTransvection_add_zsmul]

/-- For every $\alpha_+ \in R_+^{\mathrm{aff}}$, $(w_{\alpha_+} \mu_{t,4})^2 =
\mathcal{M}[2\alpha_+]$ under left-to-right wall composition. -/
theorem wallComp_weylReflection_muTN_four_sq {r : dp9Lattice} (hr : r ∈ affineRootPlus) :
    wallComp (weylReflection r (integralNorm_of_mem_affineRootPlus hr)) (muTN 4) ^ 2 =
      fluxMonodromy r (mem_affineE8_of_mem_affineRootPlus hr) := by
  obtain ⟨v, hv⟩ := affineRootPlusEquiv.surjective ⟨r, hr⟩
  have hr_eq : r = affineRootPlusOfVec v := by
    rw [← coe_affineRootPlusEquiv v]
    exact (congrArg Subtype.val hv).symm
  subst hr_eq
  have hmu_r : (muTN 4).carrierEquiv (affineRootPlusOfVec v) =
      ellipticFiber - affineRootPlusOfVec v := by
    rw [affineRootPlusOfVec_apply, map_sub, map_add, map_zsmul, map_sum]
    simp only [muTN_eq_muTVec, muTVec_carrierEquiv_rulingSection, muTVec_carrierEquiv_rulingFiber,
      bitHalfWeight_prefixBitVector]
    have hm :
        (∑ x : Fin 8, (muTVec (prefixBitVector 4)).carrierEquiv
            (bitVal (v.1 x) • matterCurve x)) =
          (2 * bitHalfWeight v) • rulingFiber -
            ∑ x : Fin 8, bitVal (v.1 x) • matterCurve x := by
      have hterm : ∀ i : Fin 8,
          (muTVec (prefixBitVector 4)).carrierEquiv (bitVal (v.1 i) • matterCurve i) =
            bitVal (v.1 i) • rulingFiber - bitVal (v.1 i) • matterCurve i := fun i ↦ by
        rw [map_zsmul, muTVec_carrierEquiv_matterCurve]
        have hi : (prefixBitVector 4).1 i = 1 := by fin_cases i <;> decide
        simp [hi, smul_sub]
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← two_mul_bitHalfWeight v]
    have hp : (∑ i : Fin 8, bitVal ((prefixBitVector 4).1 i) • matterCurve i) =
        ∑ i : Fin 8, matterCurve i :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : bitVal ((prefixBitVector 4).1 i) = 1 := by fin_cases i <;> decide
        rw [hi, one_smul]
    rw [hm, hp, ellipticFiber_def, two_nsmul, two_nsmul]
    have h4 : ((4 : ℕ) : ℤ) • rulingFiber + (bitHalfWeight v - 1) • rulingFiber -
        (2 * bitHalfWeight v) • rulingFiber =
        (rulingFiber + rulingFiber) - (bitHalfWeight v - 1) • rulingFiber := by
      have h2 : rulingFiber + rulingFiber = (2 : ℤ) • rulingFiber := (two_zsmul _).symm
      rw [h2, ← add_smul, ← sub_smul, ← sub_smul]; congr 1; ring
    calc
      rulingSection + ((4 : ℕ) : ℤ) • rulingFiber - ∑ i : Fin 8, matterCurve i +
          (bitHalfWeight v - 1) • rulingFiber -
          ((2 * bitHalfWeight v) • rulingFiber -
            ∑ x : Fin 8, bitVal (v.1 x) • matterCurve x) =
        rulingSection +
          (((4 : ℕ) : ℤ) • rulingFiber + (bitHalfWeight v - 1) • rulingFiber -
            (2 * bitHalfWeight v) • rulingFiber) -
          ∑ i : Fin 8, matterCurve i + ∑ x : Fin 8, bitVal (v.1 x) • matterCurve x := by abel
      _ = rulingFiber + rulingFiber + (rulingSection + rulingSection) -
            ∑ i : Fin 8, matterCurve i -
            (rulingSection + (bitHalfWeight v - 1) • rulingFiber -
              ∑ i : Fin 8, bitVal (v.1 i) • matterCurve i) := by rw [h4]; abel
  set hn := integralNorm_of_mem_affineRootPlus hr
  have hconj := weylReflection_conj (muTN 4) (affineRootPlusOfVec v) hn
  have hinv : (muTN 4)⁻¹ = muTN 4 := inv_eq_of_mul_eq_one_right (muTN_mul_self 4)
  rw [hinv] at hconj
  have hsq_eq :
      wallComp (weylReflection (affineRootPlusOfVec v) hn) (muTN 4) ^ 2 =
        (muTN 4 * weylReflection (affineRootPlusOfVec v) hn * muTN 4) *
          weylReflection (affineRootPlusOfVec v) hn := by
    rw [sq, wallComp]; simp only [mul_assoc]
  rw [hsq_eq, hconj]
  apply dp9Isom_ext; intro x
  simp only [dp9Isom_mul_carrierEquiv, weylReflection_carrierEquiv_apply,
    fluxMonodromy_carrierEquiv_apply, hmu_r]
  set r0 := affineRootPlusOfVec v
  set a := dp9Lattice.integralForm r0 x
  set b := dp9Lattice.integralForm ellipticFiber x
  have hrE : dp9Lattice.integralForm r0 ellipticFiber = 0 :=
    (mem_affineE8Submodule_iff _).mp (mem_affineE8_of_mem_affineRootPlus hr)
  have hEr : dp9Lattice.integralForm ellipticFiber r0 = 0 := by
    rw [dp9Lattice.isSymm_integralForm.eq, hrE]
  have hrr : dp9Lattice.integralForm r0 r0 = -2 := by
    rw [← IntegralLattice.integralNorm_apply, hn]
  have hform_diff :
      dp9Lattice.integralForm (ellipticFiber - r0) (x + a • r0) = b - a + 2 * a := by
    simp only [map_sub, map_add, map_zsmul, LinearMap.sub_apply, hEr, hrr, zsmul_eq_mul,
      Int.cast_id]
    ring
  rw [hform_diff, hn]
  have hdiv : (-2 : ℤ) / 2 = -1 := by decide
  rw [hdiv, neg_one_mul, neg_smul, sub_neg_eq_add, smul_sub]
  have hcE : (b - a + 2 * a) • ellipticFiber = a • ellipticFiber + b • ellipticFiber := by
    rw [← add_smul]; congr 1; ring
  have hcr : a • r0 - (b - a + 2 * a) • r0 = -(b • r0) := by
    rw [← sub_smul, ← neg_smul]; congr 1; ring
  calc
    x + a • r0 + ((b - a + 2 * a) • ellipticFiber - (b - a + 2 * a) • r0) =
        x + (b - a + 2 * a) • ellipticFiber + (a • r0 - (b - a + 2 * a) • r0) := by abel
    _ = x + a • ellipticFiber - b • r0 + b • ellipticFiber := by rw [hcE, hcr]; abel

/-- For every $\alpha_- \in R_-^{\mathrm{aff}}$, $(\mu_{t,4} w_{\alpha_-})^2 =
\mathcal{M}[2\alpha_-]$ under left-to-right wall composition. -/
theorem wallComp_muTN_four_weylReflection_sq {r : dp9Lattice} (hr : r ∈ affineRootMinus) :
    wallComp (muTN 4) (weylReflection r (integralNorm_of_mem_affineRootMinus hr)) ^ 2 =
      fluxMonodromy r (mem_affineE8_of_mem_affineRootMinus hr) := by
  obtain ⟨hE, hn, hF⟩ := (mem_affineRootMinus_iff r).mp hr
  have hmr : -r ∈ affineRootPlus := by
    rw [mem_affineRootPlus_iff]
    exact ⟨affineE8Submodule.neg_mem hE, by rw [IntegralLattice.integralNorm_neg, hn],
      by simp [hF]⟩
  have hplus := wallComp_weylReflection_muTN_four_sq hmr
  set hnr := integralNorm_of_mem_affineRootMinus hr
  have hw_eq : weylReflection (-r) (integralNorm_of_mem_affineRootPlus hmr) =
      weylReflection r hnr :=
    weylReflection_neg r hnr
  rw [hw_eq] at hplus
  have hprod_one :
      wallComp (weylReflection r hnr) (muTN 4) ^ 2 *
        wallComp (muTN 4) (weylReflection r hnr) ^ 2 = 1 := by
    set w := weylReflection r hnr
    set m := muTN 4
    have hw2 : w * w = 1 := weylReflection_mul_self r hnr
    have hm2 : m * m = 1 := muTN_mul_self 4
    simp only [sq, wallComp]
    calc
      (m * w * (m * w)) * (w * m * (w * m)) =
          m * w * m * (w * w) * m * w * m := by simp only [mul_assoc]
      _ = m * w * (m * m) * w * m := by rw [hw2, mul_one]; simp only [mul_assoc]
      _ = m * (w * w) * m := by rw [hm2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hw2, mul_one, hm2]
  have hflux_inv : (fluxMonodromy (-r) (mem_affineE8_of_mem_affineRootPlus hmr))⁻¹ =
      fluxMonodromy r (mem_affineE8_of_mem_affineRootMinus hr) := by
    rw [fluxMonodromy, ← IntegralLattice.eichlerTransvection_neg]
    congr 1; ext1; simp
  rw [hplus] at hprod_one
  rw [← hflux_inv]
  exact (inv_eq_of_mul_eq_one_right hprod_one).symm

end Papers.arxiv_2608_21238
