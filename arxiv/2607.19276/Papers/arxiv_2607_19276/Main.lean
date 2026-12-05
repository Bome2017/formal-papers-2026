module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hehui Wu, Ningyuan Yang, "A Chain-Level
   Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture", arXiv:2607.19276v1
   (arXiv:2607.19276, https://arxiv.org/abs/2607.19276). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19276.RookChainMap

/-!
# The Diagonal Rook Theorem and Norine's Antipodal-Coloring Conjecture

This module completes the formalization of `arXiv:2607.19276v1` under standard Lean axioms,
proving the diagonal rook impossibility theorem and deducing Norine's antipodal-coloring
conjecture for binary hypercubes $Q_n$ of every dimension $n \ge 2$:

1. **The diagonal rook theorem** (`isEmpty_rookLabeling`, `not_nonempty_rookLabeling`,
   `isEmpty_rookLabeling_all`): for every $K \ge 2$, applying the chain-level Borsuk--Ulam
   obstruction (`AlgebraicTopology.ZModTwoAugComplexHom.isEmpty_of_exact`) in degree $d = K - 2$
   to the equivariant augmentation-preserving chain map `rookAugComplexHom q` from
   $\partial_{\mathrm{top}} I^K$ to $S(W_K)$ shows that `RookLabeling K K` is empty; combined with
   degeneracy for $r \le 1$ and pullback to $\max(N, r)$ for $r \ge 2$, `RookLabeling N r` is
   empty for all $N, r \in \mathbb{N}$.
2. **Norine's conjecture** (`hasMonochromaticAntipodalPath`,
   `exists_monochromatic_antipodal_path`): for every $n \ge 2$, every antipodal red--blue
   edge-coloring of `SimpleGraph.hypercubeGraph n` contains a monochromatic simple path joining
   some vertex $x$ to its antipode `SimpleGraph.cubeAntipode x`.
3. **Intended-domain non-vacuity and sharpness witnesses**
   (`exists_antipodalColoring_and_monochromaticAntipodalPath`,
   `exists_antipodalColoring_and_monochromaticAntipodalPath_two`,
   `exists_antipodalColoring_and_monochromaticAntipodalPath_three`,
   `nontrivial_rookObstruction_three`, `nonAntipodalColoringTwo`,
   `sharpness_not_antipodal_two`, `sharpness_dim_one`,
   `sharpness_rookLabeling_without_antipode`, `sharpness_rookLabeling_without_rook_adj`,
   `sharpness_rookLabeling_without_offDiag_two`): joint satisfiability for all $n \ge 2$ and
   explicitly on $Q_2$ and $Q_3$ (where $d = 1$ exercises positive-degree chain homology),
   failure without antipodality on $Q_2$, absence of antipodal colorings on $Q_1$, and
   necessity of each axiom of `RookLabeling`.

## Main declarations

* `Papers.arxiv_2607_19276.isEmpty_rookLabeling`,
  `Papers.arxiv_2607_19276.not_nonempty_rookLabeling`,
  `Papers.arxiv_2607_19276.isEmpty_rookLabeling_all`
* `Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath`,
  `Papers.arxiv_2607_19276.exists_monochromatic_antipodal_path`
* `Papers.arxiv_2607_19276.exists_antipodalColoring_and_monochromaticAntipodalPath`,
  `Papers.arxiv_2607_19276.exists_antipodalColoring_and_monochromaticAntipodalPath_two`,
  `Papers.arxiv_2607_19276.exists_antipodalColoring_and_monochromaticAntipodalPath_three`,
  `Papers.arxiv_2607_19276.nontrivial_rookObstruction_three`
* `Papers.arxiv_2607_19276.nonAntipodalColoringTwo`,
  `Papers.arxiv_2607_19276.sharpness_not_antipodal_two`,
  `Papers.arxiv_2607_19276.sharpness_dim_one`
* `Papers.arxiv_2607_19276.sharpness_rookLabeling_without_antipode`,
  `Papers.arxiv_2607_19276.sharpness_rookLabeling_without_rook_adj`,
  `Papers.arxiv_2607_19276.sharpness_rookLabeling_without_offDiag_two`

## Source correspondence

* `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`),
  Sections 1, 2, & 5.4:
  *  (statement L275–278, proof L1596–1636):
    `Papers.arxiv_2607_19276.isEmpty_rookLabeling`,
    `Papers.arxiv_2607_19276.not_nonempty_rookLabeling`,
    `Papers.arxiv_2607_19276.isEmpty_rookLabeling_all`.
  *  (statement L84–88, deduction L280–286):
    `Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath`,
    `Papers.arxiv_2607_19276.exists_monochromatic_antipodal_path`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19276

open SimpleGraph EuclideanSpace Convex CubicalComplex AlgebraicTopology

/-! ### 1. The Diagonal Rook Theorem -/

section DiagonalRook

/-- For every `2 ≤ K`, there is no diagonal rook labeling `RookLabeling K K` of the $K$-cube
with off-diagonal label pairs in `Omega K`. -/
theorem isEmpty_rookLabeling {K : ℕ} (hK : 2 ≤ K) : IsEmpty (RookLabeling K K) := by
  refine ⟨fun q ↦ ?_⟩
  have hEmpty :
      IsEmpty (ZModTwoAugComplexHom (cubeBoundaryAugComplex K)
        (sphericalPolyComplex (zeroSumHyperplane K))) :=
    ZModTwoAugComplexHom.isEmpty_of_exact
      (cubeBoundaryAugComplex K)
      (sphericalPolyComplex (zeroSumHyperplane K))
      (K - 2)
      (range_aug_cubeBoundaryAugComplex (by omega))
      (ker_aug_cubeBoundaryAugComplex hK)
      (fun k hk ↦ ker_d_cubeBoundaryAugComplex hK hk)
      (fun i hi ↦ subsingleton_sphericalPolyChain_zeroSumHyperplane hK hi)
      (fun i _ ↦ ker_normOp_sphericalPolyComplex (zeroSumHyperplane K) i)
  exact hEmpty.false (rookAugComplexHom q)

/-- Negated-nonemptiness form of the diagonal rook impossibility theorem: for `2 ≤ K`,
`RookLabeling K K` is not inhabited. -/
theorem not_nonempty_rookLabeling {K : ℕ} (hK : 2 ≤ K) : ¬ Nonempty (RookLabeling K K) :=
  fun ⟨q⟩ ↦ (isEmpty_rookLabeling hK).false q

private lemma isEmpty_omega_of_le_one {r : ℕ} (hr : r ≤ 1) : IsEmpty (Omega r) :=
  ⟨fun p ↦ p.2 (Fin.ext (by have := p.1.1.isLt; have := p.1.2.isLt; omega))⟩

private def extendRookLabeling {N r K : ℕ} (hNK : N ≤ K) (hrK : r ≤ K)
    (q : RookLabeling N r) : RookLabeling K K := by
  let proj : (Fin K → Bool) → (Fin N → Bool) := fun z i ↦ z (Fin.castLE hNK i)
  have hproj_ant (z : Fin K → Bool) : proj (cubeAntipode z) = cubeAntipode (proj z) :=
    funext fun i ↦ by simp [proj, cubeAntipode_apply]
  have hproj_adj {z w : Fin K → Bool} (hzw : (hypercubeGraph K).Adj z w) :
      proj z = proj w ∨ (hypercubeGraph N).Adj (proj z) (proj w) := by
    rw [hypercubeGraph_adj] at hzw
    obtain ⟨k, hne, heq⟩ := hzw
    by_cases hk : k.val < N
    · right
      rw [hypercubeGraph_adj]
      refine ⟨⟨k.val, hk⟩, hne, fun j hj ↦ ?_⟩
      apply heq (Fin.castLE hNK j)
      intro hkj
      have hval : (Fin.castLE hNK j).val = k.val := congrArg Fin.val hkj
      exact hj (Fin.ext hval)
    · left
      funext i
      apply heq (Fin.castLE hNK i)
      intro hik
      have hval : (Fin.castLE hNK i).val = k.val := congrArg Fin.val hik
      dsimp at hval
      omega
  let embed : Omega r → Omega K := fun p ↦
    Omega.mk (Fin.castLE hrK p.1.1) (Fin.castLE hrK p.1.2)
      fun h ↦ p.2 (Fin.castLE_injective hrK h)
  refine
    { toFun := fun z ↦ embed (q (proj z))
      antipode' := fun z ↦ by
        apply Omega.ext <;> simp [embed, hproj_ant]
      rook_adj' := fun {z w} hzw ↦ by
        rcases hproj_adj hzw with heq | hadj
        · left; simp [embed, heq]
        · rcases q.rook_adj hadj with h₁ | h₂
          · left; simp [embed, h₁]
          · right; simp [embed, h₂] }

/-- General impossibility corollary: for all `N, r : ℕ`, there is no rook labeling
`RookLabeling N r`. -/
theorem isEmpty_rookLabeling_all (N r : ℕ) : IsEmpty (RookLabeling N r) := by
  refine ⟨fun q ↦ ?_⟩
  by_cases hr : 2 ≤ r
  · let K : ℕ := max N r
    have hK : 2 ≤ K := le_trans hr (le_max_right N r)
    exact (isEmpty_rookLabeling hK).false
      (extendRookLabeling (le_max_left N r) (le_max_right N r) q)
  · exact (isEmpty_omega_of_le_one (by omega)).false (q (fun _ ↦ false))

end DiagonalRook

/-! ### 2. Norine's Antipodal-Coloring Conjecture -/

section NorineConjecture

/-- **Norine's antipodal-coloring theorem**: for every `2 ≤ n`, every antipodal red--blue
edge-coloring `c` of `hypercubeGraph n` contains a monochromatic simple path joining some vertex
to its antipode. -/
theorem hasMonochromaticAntipodalPath {n : ℕ} (hn : 2 ≤ n)
    {c : (hypercubeGraph n).edgeSet → Bool} (hc : IsAntipodalEdgeColoring c) :
    HasMonochromaticAntipodalPath c := by
  by_contra hno
  let K : ℕ := max n (redComponentCount c)
  have hK2 : 2 ≤ K := le_trans hn (le_max_left n (redComponentCount c))
  exact not_nonempty_rookLabeling hK2
    (exists_rookLabeling_of_not_hasMonochromaticAntipodalPath hc hno (le_refl K))

/-- Unpacked existential form of Norine's theorem: for every `2 ≤ n` and every antipodal
Boolean edge-coloring `c` of `hypercubeGraph n`, there exist a color `col : Bool`, a vertex
`x : Fin n → Bool`, and a simple path `p` from `x` to `cubeAntipode x` all of whose edges have
color `col`. -/
theorem exists_monochromatic_antipodal_path {n : ℕ} (hn : 2 ≤ n)
    {c : (hypercubeGraph n).edgeSet → Bool} (hc : IsAntipodalEdgeColoring c) :
    ∃ (col : Bool) (x : Fin n → Bool) (p : (hypercubeGraph n).Path x (cubeAntipode x)),
      ∀ e ∈ p.1.edges, ∀ (he : e ∈ (hypercubeGraph n).edgeSet), c ⟨e, he⟩ = col :=
  (hasMonochromaticAntipodalPath_iff c).mp (hasMonochromaticAntipodalPath hn hc)

end NorineConjecture

/-! ### 3. Joint Non-Vacuity and Sharpness Counterexamples -/

section NonVacuityAndSharpness

/-- Intended-domain joint non-vacuity for all dimensions `2 ≤ n`: `hypercubeGraph n` admits an
antipodal edge-coloring, and that coloring possesses a monochromatic antipodal path. -/
theorem exists_antipodalColoring_and_monochromaticAntipodalPath {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : (hypercubeGraph n).edgeSet → Bool,
      IsAntipodalEdgeColoring c ∧ HasMonochromaticAntipodalPath c :=
  ⟨antipodalColoringOfTwoLe n hn, isAntipodalEdgeColoring_antipodalColoringOfTwoLe n hn,
    hasMonochromaticAntipodalPath hn (isAntipodalEdgeColoring_antipodalColoringOfTwoLe n hn)⟩

/-- Concrete joint non-vacuity on the square $Q_2$. -/
theorem exists_antipodalColoring_and_monochromaticAntipodalPath_two :
    ∃ c : (hypercubeGraph 2).edgeSet → Bool,
      IsAntipodalEdgeColoring c ∧ HasMonochromaticAntipodalPath c :=
  exists_antipodalColoring_and_monochromaticAntipodalPath (by decide)

/-- Concrete joint non-vacuity on the $3$-cube $Q_3$, where $d = K - 2 \ge 1$ exercises
positive-degree chain exactness. -/
theorem exists_antipodalColoring_and_monochromaticAntipodalPath_three :
    ∃ c : (hypercubeGraph 3).edgeSet → Bool,
      IsAntipodalEdgeColoring c ∧ HasMonochromaticAntipodalPath c :=
  exists_antipodalColoring_and_monochromaticAntipodalPath (by decide)

/-- At $K = 3$ ($d = 1$), both the cubical source chain modules in degrees $1$ and $2$ and the
target spherical polyhedral chain module in degree $1$ are nontrivial, while `RookLabeling 3 3`
is empty. -/
theorem nontrivial_rookObstruction_three :
    Nontrivial ((cubeBoundaryTop 3).CubicalChain (ZMod 2) 1) ∧
      Nontrivial ((cubeBoundaryTop 3).CubicalChain (ZMod 2) 2) ∧
      Nontrivial (SphericalPolyChain (zeroSumHyperplane 3) 1) ∧
      IsEmpty (RookLabeling 3 3) :=
  ⟨nontrivial_cubicalChain_cubeBoundaryTop_of_lt (by decide),
    nontrivial_cubicalChain_cubeBoundaryTop_of_lt (by decide),
    ⟨0, radialChain witnessRootPair, radialChain_witnessRootPair_ne_zero.symm⟩,
    isEmpty_rookLabeling (by decide)⟩

/-- Explicit non-antipodal Boolean edge-coloring of $Q_2$ assigning `true` to edges along which
coordinate `0` changes and `false` to edges along which coordinate `0` is fixed. -/
def nonAntipodalColoringTwo (e : (hypercubeGraph 2).edgeSet) : Bool :=
  Sym2.lift ⟨fun u v ↦ !(u 0 == v 0), fun u v ↦ by simp [Bool.beq_comm]⟩ e.1

/-- Definitional unfolding of `nonAntipodalColoringTwo`. -/
theorem nonAntipodalColoringTwo_def (e : (hypercubeGraph 2).edgeSet) :
    nonAntipodalColoringTwo e =
      Sym2.lift ⟨fun u v ↦ !(u 0 == v 0), fun u v ↦ by simp [Bool.beq_comm]⟩ e.1 := by
  rfl

/-- Evaluation of `nonAntipodalColoringTwo` on an explicit adjacent pair `{u, v}` in $Q_2$. -/
@[simp, grind =]
theorem nonAntipodalColoringTwo_mk {u v : Fin 2 → Bool} (h : (hypercubeGraph 2).Adj u v) :
    nonAntipodalColoringTwo ⟨s(u, v), h⟩ = !(u 0 == v 0) := by
  rfl

private lemma walk_coord_eq_of_monochromatic_nonAntipodalColoringTwo {col : Bool}
    {x y : Fin 2 → Bool} (w : (hypercubeGraph 2).Walk x y)
    (hw : ∀ e ∈ w.edges, ∀ (he : e ∈ (hypercubeGraph 2).edgeSet),
      nonAntipodalColoringTwo ⟨e, he⟩ = col) :
    (if col then x 1 else x 0) = (if col then y 1 else y 0) := by
  induction w with
  | nil => rfl
  | @cons a b z hadj w' ih =>
    have hhead : nonAntipodalColoringTwo ⟨s(a, b), hadj⟩ = col :=
      hw s(a, b) (by simp) hadj
    have htail : (if col then b 1 else b 0) = (if col then z 1 else z 0) :=
      ih fun e he hed ↦ hw e (List.mem_cons_of_mem _ he) hed
    rw [nonAntipodalColoringTwo_mk] at hhead
    rw [← htail]
    rw [hypercubeGraph_adj] at hadj
    obtain ⟨k, hkne, hkeq⟩ := hadj
    cases col
    · have hab0 : a 0 = b 0 := by
        cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp_all
      exact hab0
    · have hk0 : k = 0 := by
        fin_cases k
        · rfl
        · exfalso
          have hab0 : a 0 = b 0 := hkeq 0 (by decide)
          simp [hab0] at hhead
      subst hk0
      exact hkeq 1 (by decide)

/-- Sharpness of `IsAntipodalEdgeColoring` on $Q_2$: there exists a red--blue edge-coloring of
`hypercubeGraph 2` that is not antipodal and admits no monochromatic antipodal path. -/
theorem sharpness_not_antipodal_two :
    ∃ c : (hypercubeGraph 2).edgeSet → Bool,
      ¬ IsAntipodalEdgeColoring c ∧ ¬ HasMonochromaticAntipodalPath c := by
  refine ⟨nonAntipodalColoringTwo, ?_, ?_⟩
  · intro hc
    let u : Fin 2 → Bool := ![false, false]
    let v : Fin 2 → Bool := ![true, false]
    have hadj : (hypercubeGraph 2).Adj u v := by
      rw [hypercubeGraph_adj]
      refine ⟨0, by decide, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · rfl
    have he := hc ⟨s(u, v), hadj⟩
    rw [antipodalEdge_mk hadj, nonAntipodalColoringTwo_mk, nonAntipodalColoringTwo_mk] at he
    simp [u, v, cubeAntipode_apply] at he
  · rintro ⟨col, u, p, hp⟩
    have hinv := walk_coord_eq_of_monochromatic_nonAntipodalColoringTwo p.1 hp
    cases col <;> simp [cubeAntipode_apply] at hinv

/-- Sharpness of the dimension bound `2 ≤ n` at `n = 1`: `hypercubeGraph 1` admits no antipodal
edge-coloring at all, whereas every constant edge-coloring on `hypercubeGraph 1` trivially has a
monochromatic antipodal path along its unique edge. -/
theorem sharpness_dim_one :
    (¬ ∃ c : (hypercubeGraph 1).edgeSet → Bool, IsAntipodalEdgeColoring c) ∧
      (∃ c : (hypercubeGraph 1).edgeSet → Bool, HasMonochromaticAntipodalPath c) := by
  refine ⟨not_exists_isAntipodalEdgeColoring_one, ⟨fun _ ↦ true, ?_⟩⟩
  let u : Fin 1 → Bool := fun _ ↦ false
  have hadj : (hypercubeGraph 1).Adj u (cubeAntipode u) := by
    rw [hypercubeGraph_adj]
    refine ⟨0, by decide, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩
  exact hasMonochromaticAntipodalPath_of_walk (col := true) (Walk.cons hadj Walk.nil)
    fun _ _ _ ↦ rfl

/-- Sharpness of the antipodal equivariance axiom in `RookLabeling`: for every `2 ≤ K`, a
constant off-diagonal labeling satisfies rook adjacency on `hypercubeGraph K` while failing
antipodal equivariance. -/
theorem sharpness_rookLabeling_without_antipode {K : ℕ} (hK : 2 ≤ K) :
    ∃ f : (Fin K → Bool) → Omega K,
      (∀ ⦃x y⦄, (hypercubeGraph K).Adj x y →
        (f x).1.1 = (f y).1.1 ∨ (f x).1.2 = (f y).1.2) ∧
        ¬ ∀ x, f (cubeAntipode x) = (f x).swap := by
  let p₀ : Omega K := Omega.mk ⟨0, by omega⟩ ⟨1, by omega⟩ (by
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega)
  refine ⟨fun _ ↦ p₀, fun _ _ _ ↦ Or.inl rfl, fun hant ↦ ?_⟩
  exact Omega.swap_ne p₀ (hant (fun _ ↦ false)).symm

/-- Sharpness of the rook adjacency axiom in `RookLabeling`: for every `2 ≤ K`, labeling vertices
according to coordinate `0` satisfies antipodal equivariance on `hypercubeGraph K` while failing
rook adjacency. -/
theorem sharpness_rookLabeling_without_rook_adj {K : ℕ} (hK : 2 ≤ K) :
    ∃ f : (Fin K → Bool) → Omega K,
      (∀ x, f (cubeAntipode x) = (f x).swap) ∧
        ¬ ∀ ⦃x y⦄, (hypercubeGraph K).Adj x y →
          (f x).1.1 = (f y).1.1 ∨ (f x).1.2 = (f y).1.2 := by
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  let p₀ : Omega K := Omega.mk i₀ i₁ h01
  let f : (Fin K → Bool) → Omega K := fun x ↦ bif x i₀ then p₀.swap else p₀
  refine ⟨f, fun x ↦ ?_, fun hadj_all ↦ ?_⟩
  · simp only [f, cubeAntipode_apply]
    cases x i₀ <;> simp
  · let u : Fin K → Bool := fun _ ↦ false
    let v : Fin K → Bool := Function.update u i₀ true
    have hadj : (hypercubeGraph K).Adj u v := by
      rw [hypercubeGraph_adj]
      refine ⟨i₀, by simp [u, v], fun j hj ↦ ?_⟩
      simp [v, hj]
    have hrook := hadj_all hadj
    have hu : f u = p₀ := by simp [f, u]
    have hv : f v = p₀.swap := by simp [f, v]
    rw [hu, hv] at hrook
    rcases hrook with h₁ | h₂
    · exact h01 h₁
    · exact h01 h₂.symm

/-- Sharpness of the off-diagonal requirement `a ≠ b` in `RookLabeling` on $Q_2$: allowing
diagonal pairs in `Fin 2 × Fin 2` admits a map `(Fin 2 → Bool) → Fin 2 × Fin 2` satisfying both
antipodal swap equivariance and rook adjacency on `hypercubeGraph 2`. -/
theorem sharpness_rookLabeling_without_offDiag_two :
    ∃ f : (Fin 2 → Bool) → Fin 2 × Fin 2,
      (∀ x, f (cubeAntipode x) = (f x).swap) ∧
        (∀ ⦃x y⦄, (hypercubeGraph 2).Adj x y →
          (f x).1 = (f y).1 ∨ (f x).2 = (f y).2) := by
  let f : (Fin 2 → Bool) → Fin 2 × Fin 2 := fun x ↦
    (bif x 0 && x 1 then 1 else 0, bif !x 0 && !x 1 then 1 else 0)
  refine ⟨f, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [f, cubeAntipode_apply, Bool.not_not, Prod.swap_prod_mk]
  · rw [hypercubeGraph_adj] at hxy
    obtain ⟨k, hkne, hkeq⟩ := hxy
    fin_cases k
    · have h1 : x 1 = y 1 := hkeq 1 (by decide)
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all [f]
    · have h0 : x 0 = y 0 := hkeq 0 (by decide)
      cases hx1 : x 1 <;> cases hy1 : y 1 <;> cases hy0 : y 0 <;> simp_all [f]

end NonVacuityAndSharpness

end Papers.arxiv_2607_19276
