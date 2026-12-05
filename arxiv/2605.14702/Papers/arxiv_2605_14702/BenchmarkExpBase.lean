module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.ExpGreen

/-!
# Benchmark Base Frequency Exponential Certificates and Root Guards

This module provides checkpointed exponential squaring binary search trees (`ExpCert`, `ExpTree`),
literal `CBall` evaluations for the Brouwer benchmark root pair `(r₁, r₂)`, and kernel verification
of all 80 base frequency exponentials (`k₅ = 0`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.ExpCert`, `Papers.arxiv_2605_14702.ExpTree`,
  `Papers.arxiv_2605_14702.ExpTree.evalKey_exp_eq`,
  `Papers.arxiv_2605_14702.evalAt1_eq_fast`: balanced binary search tree certifying `CBall.exp`
  evaluations via 3-step squaring checkpoints.
* `Papers.arxiv_2605_14702.baseTree`, `Papers.arxiv_2605_14702.baseTree_ok`: certified
  exponential table for all 80 base frequency combinations (`k₅ = 0`) at `(r₁, r₂)`.

## Source correspondence

* Sections III–V (`eq:stuart_landau`, `eq:alphabetaformulas`), Appendix B.2–B.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Checkpointed `CBall.exp` Binary Search Tree Engine -/

/-- Perform 3 consecutive squarings ($x \mapsto x^{2^3} = x^8$) in `CBall`. -/
def sq3 (x : CBall) : CBall :=
  let y := x.mul x
  let z := y.mul y
  z.mul z

end Papers.arxiv_2605_14702

end

public section

namespace Papers.arxiv_2605_14702

private theorem CBall_exp_eq (a : CBall) :
    a.exp = Nat.iterate (fun u ↦ u.mul u) 9 a.expBase := rfl

private theorem ExpKey_cmp_eq (a b : ExpKey) :
    ExpKey.cmp a b =
      match compare a.k1 b.k1 with
      | .eq =>
        match compare a.k2 b.k2 with
        | .eq =>
          match compare a.k3 b.k3 with
          | .eq =>
            match compare a.k4 b.k4 with
            | .eq => compare a.k5 b.k5
            | o => o
          | o => o
        | o => o
      | o => o := rfl

theorem exp_of_steps {a x0 x3 x6 x9 : CBall}
    (h0 : a.expBase = x0) (h3 : sq3 x0 = x3) (h6 : sq3 x3 = x6) (h9 : sq3 x6 = x9) :
    a.exp = x9 := by
  rw [CBall_exp_eq, h0]
  have h1 : Nat.iterate (fun u ↦ u.mul u) 9 x0 =
      Nat.iterate (fun u ↦ u.mul u) 6 (sq3 x0) := by simp only [sq3, Nat.iterate]
  have h2 : Nat.iterate (fun u ↦ u.mul u) 6 x3 =
      Nat.iterate (fun u ↦ u.mul u) 3 (sq3 x3) := by simp only [sq3, Nat.iterate]
  have h3' : Nat.iterate (fun u ↦ u.mul u) 3 x6 = sq3 x6 := by simp only [sq3, Nat.iterate]
  rw [h1, h3, h2, h6, h3', h9]

theorem expKeyEqOfCmpEq {a b : ExpKey} (h : ExpKey.cmp a b = .eq) : a = b := by
  rw [ExpKey_cmp_eq] at h
  cases hk1 : compare a.k1 b.k1 <;> rw [hk1] at h <;> dsimp only at h
  · exact absurd h (by decide)
  · cases hk2 : compare a.k2 b.k2 <;> rw [hk2] at h <;> dsimp only at h
    · exact absurd h (by decide)
    · cases hk3 : compare a.k3 b.k3 <;> rw [hk3] at h <;> dsimp only at h
      · exact absurd h (by decide)
      · cases hk4 : compare a.k4 b.k4 <;> rw [hk4] at h <;> dsimp only at h
        · exact absurd h (by decide)
        · have e1 := Int.compare_eq_eq.mp hk1
          have e2 := Int.compare_eq_eq.mp hk2
          have e3 := Int.compare_eq_eq.mp hk3
          have e4 := Int.compare_eq_eq.mp hk4
          have e5 := Int.compare_eq_eq.mp h
          cases a; cases b; simp_all
        · exact absurd h (by decide)
      · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact absurd h (by decide)

end Papers.arxiv_2605_14702

end

@[expose] public section

namespace Papers.arxiv_2605_14702

/-- 3-step squaring checkpoint certificate for `CBall.exp (B.evalKey key)`. -/
structure ExpCert where
  /-- Symbolic 5-integer frequency key. -/
  key : ExpKey
  /-- Initial base exponential `expBase`. -/
  x0 : CBall
  /-- Third squaring checkpoint (`2^3` iterations). -/
  x3 : CBall
  /-- Sixth squaring checkpoint (`2^6` iterations). -/
  x6 : CBall
  /-- Final ninth squaring checkpoint (`2^9` iterations). -/
  x9 : CBall
  deriving DecidableEq

/-- Binary search tree of certified `ExpCert` exponential checkpoints. -/
inductive ExpTree where
  | leaf
  | node (c : ExpCert) (l r : ExpTree)

/-- Kernel-computable verification predicate checking all checkpoint squarings in an `ExpTree`. -/
def ExpTree.ok (B : ExpEnvBall) : ExpTree → Bool
  | .leaf => true
  | .node c l r =>
    let a := B.evalKey c.key
    (a.expBase == c.x0) && (sq3 c.x0 == c.x3) && (sq3 c.x3 == c.x6) &&
    (sq3 c.x6 == c.x9) && l.ok B && r.ok B

/-- Look up a certified `CBall` exponential value by `ExpKey` in an `ExpTree`. -/
def ExpTree.lookup : ExpTree → ExpKey → Option CBall
  | .leaf, _ => none
  | .node c l r, k =>
    match ExpKey.cmp k c.key with
    | .eq => some c.x9
    | .lt => l.lookup k
    | .gt => r.lookup k

/-- Totalized `ExpTree` lookup defaulting missing keys to `CBall.zero`. -/
def ExpTree.get (t : ExpTree) (k : ExpKey) : CBall :=
  (t.lookup k).getD CBall.zero

end Papers.arxiv_2605_14702

end

public section

namespace Papers.arxiv_2605_14702

theorem ExpTree.evalKey_exp_eq {B : ExpEnvBall} {t : ExpTree}
    (hok : t.ok B = true) {k : ExpKey} {v : CBall} (hlook : t.lookup k = some v) :
    (B.evalKey k).exp = v := by
  induction t with
  | leaf => simp [ExpTree.lookup] at hlook
  | node c l r ihl ihr =>
    simp only [ExpTree.ok, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [ExpTree.lookup] at hlook
    cases hcmp : ExpKey.cmp k c.key <;> rw [hcmp] at hlook
    · exact ihl hok.1.2 hlook
    · have hk := expKeyEqOfCmpEq hcmp
      simp only [Option.some.injEq] at hlook
      rw [hk, ← hlook]
      exact exp_of_steps hok.1.1.1.1.1 hok.1.1.1.1.2 hok.1.1.1.2 hok.1.1.2
    · exact ihr hok.2 hlook

end Papers.arxiv_2605_14702

end

@[expose] public section

namespace Papers.arxiv_2605_14702

/-- Look up `k.exp` from `t0` (`k.k5 = 0`) or `t1` (`k.k5 ≠ 0`). -/
def getExp (t0 t1 : ExpTree) (k : ExpKey) : CBall :=
  if k.k5 == 0 then t0.get k else t1.get k

/-- Check whether `k` is certified in `t0` (`k.k5 = 0`) or `t1` (`k.k5 ≠ 0`). -/
def hasExp (t0 t1 : ExpTree) (k : ExpKey) : Bool :=
  if k.k5 == 0 then (t0.lookup k).isSome else (t1.lookup k).isSome

end Papers.arxiv_2605_14702

end

public section

namespace Papers.arxiv_2605_14702

private theorem ExpEnvBall_evalKey_k5_eq (r1 r2 ilam : CBall) (k : ExpKey) :
    (ExpEnvBall.mk r1 r2 ilam).evalKey k =
      let a1 := ExpEnvBall.addTermIf CBall.zero k.k1 r1
      let a2 := ExpEnvBall.addTermIf a1 k.k2 r2
      let a3 := ExpEnvBall.addTermIf a2 k.k3 r1.conj
      let a4 := ExpEnvBall.addTermIf a3 k.k4 r2.conj
      if k.k5 = 0 then a4 else a4.add (ilam.scaleInt k.k5) := rfl

private theorem evalKey_eq_zero_ilam {r1 r2 ilam : CBall} {k : ExpKey} (hk : k.k5 = 0) :
    (ExpEnvBall.mk r1 r2 ilam).evalKey k = (ExpEnvBall.mk r1 r2 CBall.zero).evalKey k := by
  rw [ExpEnvBall_evalKey_k5_eq, ExpEnvBall_evalKey_k5_eq]
  simp only [hk, ↓reduceIte]

theorem evalKey_exp_eq_getExp {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    {k : ExpKey} (hcov : hasExp t0 t1 k = true) :
    ((ExpEnvBall.mk r1 r2 ilam).evalKey k).exp = getExp t0 t1 k := by
  by_cases hk : k.k5 = 0
  · have hcov' : (t0.lookup k).isSome = true := by simpa [hasExp, hk] using hcov
    rcases Option.isSome_iff_exists.mp hcov' with ⟨v, hv⟩
    rw [evalKey_eq_zero_ilam hk, t0.evalKey_exp_eq h0 hv]
    simp [getExp, ExpTree.get, hk, hv]
  · have hk' : (k.k5 == 0) = false := beq_false_of_ne hk
    have hcov' : (t1.lookup k).isSome = true := by simpa [hasExp, hk'] using hcov
    rcases Option.isSome_iff_exists.mp hcov' with ⟨v, hv⟩
    rw [t1.evalKey_exp_eq h1 hv]
    simp [getExp, ExpTree.get, hk', hv]

end Papers.arxiv_2605_14702

end

@[expose] public section

namespace Papers.arxiv_2605_14702

/-- Checkpointed tree-backed evaluator for `ExpBall.evalAt1` at $u = 1$. -/
def evalAt1Fast (t0 t1 : ExpTree) (A : ExpBall) : CBall :=
  A.foldl
    (fun acc t ↦
      let val := t.c0.add t.c1
      let term := if t.key == ExpKey.zero then val else val.mul (getExp t0 t1 t.key)
      acc.add term)
    CBall.zero

end Papers.arxiv_2605_14702

end

public section

namespace Papers.arxiv_2605_14702

private theorem ExpBall_evalAt1_eq (B : ExpEnvBall) (A : ExpBall) :
    A.evalAt1 B =
      A.foldl
        (fun acc t ↦
          let val := t.c0.add t.c1
          let term := if t.key == ExpKey.zero then val else val.mul (B.evalKey t.key).exp
          acc.add term)
        CBall.zero := rfl

theorem evalAt1_eq_fast {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    {A : ExpBall}
    (hcov : A.all (fun t ↦ t.key == ExpKey.zero || hasExp t0 t1 t.key) = true) :
    A.evalAt1 ⟨r1, r2, ilam⟩ = evalAt1Fast t0 t1 A := by
  rw [ExpBall_evalAt1_eq]
  unfold evalAt1Fast
  have gen : ∀ (acc : CBall) (L : ExpBall),
      L.all (fun t ↦ t.key == ExpKey.zero || hasExp t0 t1 t.key) = true →
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add t.c1
        else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key).exp)) acc =
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add t.c1
        else (t.c0.add t.c1).mul (getExp t0 t1 t.key))) acc := by
    intro acc L hL
    induction L generalizing acc with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hL
      rw [List.foldl_cons, List.foldl_cons]
      have hterm : (if t.key == ExpKey.zero then t.c0.add t.c1
          else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key).exp) =
          (if t.key == ExpKey.zero then t.c0.add t.c1
          else (t.c0.add t.c1).mul (getExp t0 t1 t.key)) := by
        split_ifs with h0k
        · rfl
        · rw [evalKey_exp_eq_getExp h0 h1 (hL.1.resolve_left h0k)]
      rw [hterm]
      exact ih _ hL.2
  exact gen CBall.zero A hcov

end Papers.arxiv_2605_14702

end

@[expose] public section

namespace Papers.arxiv_2605_14702

/-! ### Section 2: Benchmark Ball Constants, Certified Roots, and `baseTree` -/

/-- Ball enclosure for critical follower force $\tilde{\mathcal{F}}_c$ on benchmark box. -/
def fcBall : CBall := ⟨19730712081136, 0, 1099513⟩
/-- Ball enclosure for critical Hopf frequency $\omega_c$ on benchmark box. -/
def wcBall : CBall := ⟨77233202417860, 0, 1099513⟩
/-- Exact integer `CBall` for $\kappa = 20$. -/
def k20Ball : CBall := CBall.ofInt 20
/-- Exact rational `CBall` enclosure for $\tilde{\gamma}_3 = 1/20$. -/
def gt3Ball : CBall := CBall.one.divNat 20
/-- Ball enclosure for compressed axial ratio $\nu = 1 - \tilde{\mathcal{F}}_c / 20$. -/
def nuBall : CBall := CBall.one.sub (fcBall.divNat 20)
/-- Ball enclosure for the quadratic characteristic discriminant. -/
def discBall : CBall := (fcBall.mul fcBall).sub ((wcBall.scaleNat 4).mulI)
/-- Ball enclosure for the right-half-plane square root of the discriminant. -/
def sqrtDiscBall : CBall := discBall.rhpSqrt
/-- Ball enclosure for $z_1 + z_2 = -\tilde{\mathcal{F}}_c + i\omega_c / 10$. -/
def sumBall : CBall := fcBall.neg.add (wcBall.divNat 10).mulI
/-- Ball enclosure for characteristic quadratic root $z_1 = r_1^2$. -/
def z1Ball : CBall := (sumBall.add sqrtDiscBall).divNat 2
/-- Ball enclosure for characteristic quadratic root $z_2 = r_2^2$. -/
def z2Ball : CBall := (sumBall.sub sqrtDiscBall).divNat 2
/-- Ball enclosure for spectral root $r_1$. -/
def r1Ball : CBall := z1Ball.rhpSqrt
/-- Ball enclosure for spectral root $r_2$. -/
def r2Ball : CBall := z2Ball.rhpSqrt
/-- Ball enclosure for $\mu = \kappa\nu + \tilde{\mathcal{F}}_c$. -/
def muBall : CBall := (k20Ball.mul nuBall).add fcBall
/-- Ball enclosure for $\mu\nu + i\omega_c \tilde{\gamma}_3$. -/
def zBall : CBall := (muBall.mul nuBall).add ((wcBall.mul gt3Ball).mulI)
/-- Ball enclosure for spectral shift $z - \mu^2/\kappa$. -/
def shiftBall : CBall := zBall.sub ((muBall.mul muBall).div k20Ball)
/-- Ball enclosure for spectral coefficient $b_1 = \mathrm{shift} - r_1^2$. -/
def b1Ball : CBall := shiftBall.sub (r1Ball.mul r1Ball)
/-- Ball enclosure for spectral coefficient $b_2 = \mathrm{shift} - r_2^2$. -/
def b2Ball : CBall := shiftBall.sub (r2Ball.mul r2Ball)

/-- Literal complex ball enclosure matching `r1Ball`. -/
def r1Lit : CBall := ⟨927002015496, -76067588389, 2707017⟩
/-- Literal complex ball enclosure matching `r2Ball`. -/
def r2Lit : CBall := ⟨893352971974, 4831746407754, 10833830⟩
/-- Literal complex ball enclosure matching `nuBall`. -/
def nuLit : CBall := ⟨112976023719, 0, 54977⟩
/-- Literal complex ball enclosure matching `muBall`. -/
def muLit : CBall := ⟨21990232555516, 0, 2199055⟩
/-- Literal complex ball enclosure matching `b1Ball`. -/
def b1Lit : CBall := ⟨-20507008063144, 3989925808998, 10530934⟩
/-- Literal complex ball enclosure matching `b2Ball`. -/
def b2Lit : CBall := ⟨776295981919, -3989925808971, 109799049⟩
/-- Base frequency literal `ExpEnvBall` with zero $i\lambda$ slot. -/
def baseEnvLit : ExpEnvBall := ⟨r1Lit, r2Lit, CBall.zero⟩

/-- Checkpointed balanced BST certifying all 80 base frequency exponentials (`k5 = 0`). -/
def baseTree : ExpTree :=
  (.node ⟨⟨0, 0, 0, 1, 0⟩,
    ⟨1101217280448, -9451876254, 21369⟩, ⟨1110935263649, -76400526320, 177971⟩,
    ⟨1038004850582, -635415400477, 1867482⟩, ⟨-774585095504, 2353603047403, 41790713⟩⟩
   (.node ⟨⟨-1, 0, 0, 0, 0⟩,
     ⟨1097702556829, 148325063, 5307⟩, ⟨1085121574810, 1173001096, 42001⟩,
     ⟨989496338078, 8557262513, 307576⟩, ⟨472067933983, 32711313844, 1211665⟩⟩
    (.node ⟨⟨-2, 1, 0, -1, 0⟩,
      ⟨1095729901556, 19107146358, 53922⟩, ⟨1060519514606, 148897191510, 446333⟩,
      ⟨391276520667, 799994968185, 3849538⟩, ⟨-178963727987, 97191963402, 9428934⟩⟩
     (.node ⟨⟨-2, -1, 0, -1, 0⟩,
       ⟨1092423770086, 295223557, 53254⟩, ⟨1044069615646, 2257251641, 407570⟩,
       ⟨726741615265, 12570807295, 2287014⟩, ⟨39718284825, 5531008188, 1068311⟩⟩
      (.node ⟨⟨-3, 0, 0, 1, 0⟩,
        ⟨1095794339634, -8961097669, 37398⟩, ⟨1068119373863, -69976536427, 300476⟩,
        ⟨768403911616, -443395979475, 2376308⟩, ⟨-99080537710, 170865269191, 5883513⟩⟩
       (.node ⟨⟨-3, 0, 0, -1, 0⟩,
         ⟨1092314389769, 9818286876, 37488⟩, ⟨1040876183276, 74974717211, 295364⟩,
         ⟨607539943599, 393928901718, 1979235⟩, ⟨-4284748996, -38656143355, 1138443⟩⟩
        (.node ⟨⟨-3, 0, -1, 0, 0⟩,
          ⟨1092293183637, 295188266, 21301⟩, ⟨1043071583069, 2255093915, 162895⟩,
          ⟨721202599284, 12474996182, 907964⟩, ⟨37360141602, 5202622660, 402011⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨-2, -1, -1, 0, 0⟩,
         ⟨1092319536931, -9227897492, 37468⟩, ⟨1041190638238, -70473342337, 294688⟩,
         ⟨620800384244, -372681694766, 1959102⟩, ⟨-14683117146, 36014754813, 1163032⟩⟩
        (.node ⟨⟨-3, 0, 1, 0, 0⟩,
          ⟨1095896322358, 592324046, 21234⟩, ⟨1070911094429, 4630586092, 166324⟩,
          ⟨890022838474, 30799541180, 1123100⟩,
          ⟨195904095477, 55640624174, 2284253⟩⟩ .leaf .leaf)
        .leaf))
      (.node ⟨⟨-2, 0, 0, 0, 0⟩,
        ⟨1095896442413, 296162034, 10621⟩, ⟨1070918602829, 2315298459, 83123⟩,
        ⟨890422394604, 15402074261, 557162⟩, ⟨201706011080, 28088765744, 1078749⟩⟩
       (.node ⟨⟨-2, -1, 1, 0, 0⟩,
         ⟨1095925344656, -8962168990, 37396⟩, ⟨1069141372699, -70043491420, 300712⟩,
         ⟨774305445566, -446801371235, 2394148⟩, ⟨-105334424786, 181650152790, 6253802⟩⟩
        (.node ⟨⟨-2, -1, 0, 1, 0⟩,
          ⟨1095740068781, -18514909556, 53894⟩, ⟨1061153421425, -144310189221, 445361⟩,
          ⟨418709983287, -785984233130, 3834890⟩,
          ⟨-145600582227, -142389480568, 9692765⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨-2, 1, -1, 0, 0⟩,
         ⟨1095789336167, 9553365198, 37419⟩, ⟨1067806815316, 74594353870, 301179⟩,
         ⟨752609542661, 469705697491, 2401338⟩,
         ⟨-48628121543, -191434581378, 5835077⟩⟩ .leaf .leaf)))
     (.node ⟨⟨-1, -2, 0, 1, 0⟩,
       ⟨1095602502413, -28068456279, 70676⟩, ⟨1049018461345, -218012919927, 599563⟩,
       ⟨-61165533681, -891873962959, 5177425⟩, ⟨179256316728, -109358547640, 11671781⟩⟩
      (.node ⟨⟨-1, -2, -1, 0, 0⟩,
        ⟨1092262864351, -18751420331, 53993⟩, ⟨1034242666984, -142928525075, 436738⟩,
        ⟨330595322081, -647316100168, 3151001⟩, ⟨-32263618195, -23815817037, 1897604⟩⟩
       (.node ⟨⟨-2, 1, 1, 0, 0⟩,
         ⟨1099401497633, 9881989469, 37367⟩, ⟨1096146056534, 78955827733, 308048⟩,
         ⟨919029965087, 595899032895, 2965131⟩, ⟨-117480034830, -1059881241534, 30912960⟩⟩
        (.node ⟨⟨-2, 1, 0, 1, 0⟩,
          ⟨1099380153911, 297103495, 52921⟩, ⟨1098458030665, 2374838000, 423424⟩,
          ⟨1090968267299, 18871014949, 3390158⟩,
          ⟨1024347226198, 142646464580, 27206510⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨-1, -2, 0, -1, 0⟩,
         ⟨1092450126531, -9229000711, 69582⟩, ⟨1042186871094, -70540772698, 547715⟩,
         ⟨625568286177, -375543983229, 3665691⟩,
         ⟨-15609904140, 38287978280, 2295901⟩⟩ .leaf .leaf))
      (.node ⟨⟨-1, 0, -1, 0, 0⟩,
        ⟨1095896482431, 0, 10620⟩, ⟨1070921105631, 0, 83036⟩,
        ⟨890555593253, 0, 552417⟩, ⟨203652384358, 0, 1010621⟩⟩
       (.node ⟨⟨-1, -1, 0, 0, 0⟩,
         ⟨1095922882641, -9258338496, 26724⟩, ⟨1068987442164, -72354778453, 215091⟩,
         ⟨766462246901, -460126082972, 1719544⟩, ⟨-79273601915, 194442317921, 4463935⟩⟩
        (.node ⟨⟨-1, -2, 1, 0, 0⟩,
          ⟨1095871067313, -18517123061, 53891⟩, ⟨1062168755078, -144448268212, 445709⟩,
          ⟨421925780450, -792020788219, 3863664⟩,
          ⟨-154790778291, -151376994340, 10302755⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨-1, 0, 0, -1, 0⟩,
         ⟨1095920340590, 9554507328, 26731⟩, ⟨1068828515077, 74665727301, 215336⟩,
         ⟨758389771796, 473313154503, 1728436⟩,
         ⟨-51697490911, -203517784008, 4431030⟩⟩ .leaf .leaf))))
    (.node ⟨⟨0, -3, 0, 1, 0⟩,
      ⟨1095381641031, -37621011623, 87750⟩, ⟨1031768582484, -290725572789, 762785⟩,
      ⟨-526101904866, -727004180863, 6986439⟩, ⟨63781759915, 206898686840, 18127228⟩⟩
     (.node ⟨⟨-1, 2, 0, -1, 0⟩,
       ⟨1099077629869, 28454704998, 70582⟩, ⟨1075508738940, 225945020885, 612689⟩,
       ⟨-93829317058, 1091287218598, 6340822⟩, ⟨825038711428, 675618923657, 60987793⟩⟩
      (.node ⟨⟨-1, 1, 0, 0, 0⟩,
        ⟨1099404128059, 9584879856, 26689⟩, ⟨1096314194850, 76585809175, 219829⟩,
        ⟨929198524705, 579915369589, 2107708⟩, ⟨-262541415280, -1033548165545, 22396176⟩⟩
       (.node ⟨⟨-1, 0, 1, 0, 0⟩,
         ⟨1099511587626, 297139013, 10588⟩, ⟨1099509058155, 2377110279, 84793⟩,
         ⟨1099347175978, 19015948930, 683463⟩, ⟨1089003231062, 151650198112, 5786607⟩⟩
        (.node ⟨⟨-1, 0, 0, 1, 0⟩,
          ⟨1099406678190, -9287769544, 26682⟩, ⟨1096477208852, -74215432661, 219578⟩,
          ⟨939089127342, -563758232710, 2096859⟩,
          ⟨-402584403991, 987459164571, 22562431⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨-1, 2, -1, 0, 0⟩,
         ⟨1099218223555, 18870826445, 53823⟩, ⟨1088119169637, 150374059192, 455148⟩,
         ⟨496282307441, 971736459619, 4685527⟩,
         ⟨-832088998374, 614217513355, 48477418⟩⟩ .leaf .leaf))
      (.node ⟨⟨0, -3, -1, 0, 0⟩,
        ⟨1092123160279, -28274656405, 70806⟩, ⟨1022256621855, -214757709922, 587923⟩,
        ⟨-62503806463, -726954082595, 4264303⟩, ⟨31990248687, -26196610035, 2387379⟩⟩
       (.node ⟨⟨-1, 2, 1, 0, 0⟩,
         ⟨1102839169797, 19231116534, 53919⟩, ⟨1116832436435, 156803539100, 466976⟩,
         ⟨591886757198, 1210158040413, 5785349⟩, ⟨-4906860373445, 2664827108131, 256842669⟩⟩
        (.node ⟨⟨-1, 2, 0, 1, 0⟩,
          ⟨1102898990029, 9615348937, 69487⟩, ⟨1124506688245, 78555267333, 585182⟩,
          ⟨1138477772393, 710527127129, 6701999⟩,
          ⟨-1333294768953, -5248788522256, 295178577⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨0, -3, 0, -1, 0⟩,
         ⟨1092393447178, -18753662110, 86388⟩, ⟨1035232251897, -143065282053, 699353⟩,
         ⟨333134376789, -652287649493, 5079625⟩,
         ⟨-34300072844, -25319053038, 3227393⟩⟩ .leaf .leaf)))
     (.node ⟨⟨0, -1, 0, 0, 0⟩,
       ⟨1097727747472, -9421925187, 21369⟩, ⟨1083083019263, -74485089672, 174063⟩,
       ⟨847194911495, -518610961951, 1529064⟩, ⟨-152524911076, 463452109263, 8255377⟩⟩
      (.node ⟨⟨0, -1, -1, 0, 0⟩,
        ⟨1095920340590, -9554507327, 26731⟩, ⟨1068828515077, -74665727293, 215336⟩,
        ⟨758389771822, -473313154454, 1728436⟩, ⟨-51697491010, 203517783975, 4431030⟩⟩
       (.node ⟨⟨0, -2, 0, 0, 0⟩,
         ⟨1095866023111, -18813277550, 43131⟩, ⟨1061853980023, -146744306773, 357014⟩,
         ⟨408164749676, -799199493459, 3097490⟩, ⟨-174190071404, -128580708133, 8157116⟩⟩
        (.node ⟨⟨0, -3, 1, 0, 0⟩,
          ⟨1095733484500, -28071811935, 70671⟩, ⟨1050022184024, -218221519221, 600024⟩,
          ⟨-61635300240, -898723777650, 5216212⟩,
          ⟨190570836784, -116261174556, 12406171⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨0, -1, 0, -1, 0⟩,
         ⟨1096027499664, 0, 42464⟩, ⟨1071945785215, 0, 332257⟩,
         ⟨897395282528, 0, 2225245⟩, ⟨216506765308, 0, 4294966⟩⟩ .leaf .leaf))
      (.node ⟨⟨0, 0, -1, 0, 0⟩,
        ⟨1097702556829, -148325062, 5307⟩, ⟨1085121574810, -1173001088, 42001⟩,
        ⟨989496338079, -8557262454, 307576⟩, ⟨472067934002, -32711313619, 1211665⟩⟩
       (.node ⟨⟨0, -1, 1, 0, 0⟩,
         ⟨1099538115076, -9288879920, 26682⟩, ⟨1097526341049, -74286443521, 219760⟩,
         ⟨946301566326, -568088036616, 2112694⟩, ⟨-427995220744, 1049786822983, 23983493⟩⟩
        (.node ⟨⟨0, -1, 0, 1, 0⟩,
          ⟨1099349637910, -18873082500, 43062⟩, ⟨1089160304681, -150517940212, 364453⟩,
          ⟨500093879479, -979199638153, 3777067⟩,
          ⟨-884609811713, -652986447738, 41228122⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨0, 0, 0, -1, 0⟩,
         ⟨1097727747472, 9421925188, 21369⟩, ⟨1083083019261, 74485089680, 174063⟩,
         ⟨847194911455, 518610961995, 1529064⟩,
         ⟨-152524910844, -463452109294, 8255377⟩⟩ .leaf .leaf)))))
   (.node ⟨⟨1, 0, 0, 1, 0⟩,
     ⟨1103030844430, -9616498475, 26731⟩, ⟨1125582639632, -78630430634, 225307⟩,
     ⟨1147221565984, -715984152756, 2597745⟩, ⟨-1417451307514, 5580087993166, 120706678⟩⟩
    (.node ⟨⟨0, 3, 0, 1, 0⟩,
      ⟨1106350124578, 18993263340, 86388⟩, ⟨1145897615852, 158358827526, 764347⟩,
      ⟨750729752731, 1469952607797, 11302690⟩, ⟨-22814369019748, 16840728622147, 2119584264⟩⟩
     (.node ⟨⟨0, 1, 0, 1, 0⟩,
       ⟨1103006831476, 0, 42464⟩, ⟨1127786345441, 0, 347353⟩,
       ⟨1347149737893, 0, 3319341⟩, ⟨5583778493618, 0, 110067221⟩⟩
      (.node ⟨⟨0, 1, 0, -1, 0⟩,
        ⟨1099349637910, 18873082500, 43062⟩, ⟨1089160304681, 150517940212, 364453⟩,
        ⟨500093879479, 979199638153, 3777067⟩, ⟨-884609811713, 652986447738, 41228122⟩⟩
       (.node ⟨⟨0, 1, -1, 0, 0⟩,
         ⟨1099406678190, 9287769544, 26682⟩, ⟨1096477208852, 74215432661, 219578⟩,
         ⟨939089127342, 563758232710, 2096859⟩, ⟨-402584403991, -987459164571, 22562431⟩⟩
        (.node ⟨⟨0, 0, 1, 0, 0⟩,
          ⟨1101323660057, 148814358, 5307⟩, ⟨1114091208768, 1204316860, 42981⟩,
          ⟨1221667392471, 10565100821, 378497⟩,
          ⟨2548677171350, 176607163466, 6520229⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨0, 1, 0, 0, 0⟩,
         ⟨1101217280448, 9451876255, 21369⟩, ⟨1110935263649, 76400526328, 177971⟩,
         ⟨1038004850548, 635415400537, 1867482⟩,
         ⟨-774585094454, -2353603047789, 41790713⟩⟩ .leaf .leaf))
      (.node ⟨⟨0, 3, -1, 0, 0⟩,
        ⟨1102579127909, 28247191821, 70671⟩, ⟨1103664675149, 229369803590, 626760⟩,
        ⟨-91820331796, 1338861256337, 7722505⟩, ⟨4623077550347, 2820391801170, 299092793⟩⟩
       (.node ⟨⟨0, 2, 0, 0, 0⟩,
         ⟨1102844326665, 18933077562, 43131⟩, ⟨1117168830764, 154388615301, 373239⟩,
         ⟨612727798046, 1199740414353, 4620503⟩, ⟨-4492417467665, 3316137446717, 209045301⟩⟩
        (.node ⟨⟨0, 1, 1, 0, 0⟩,
          ⟨1103030844430, 9616498476, 26731⟩, ⟨1125582639632, 78630430642, 225307⟩,
          ⟨1147221565948, 715984152827, 2597745⟩,
          ⟨-1417451304947, -5580087994074, 120706678⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨0, 3, 0, -1, 0⟩,
         ⟨1102356860117, 37860576344, 87750⟩, ⟨1085516203368, 305870255543, 797440⟩,
         ⟨-789772419103, 1091362425021, 10421489⟩,
         ⟨1644951917028, -5335983087870, 464547130⟩⟩ .leaf .leaf)))
     (.node ⟨⟨1, -2, 1, 0, 0⟩,
       ⟨1099481067977, -18875338825, 53823⟩, ⟨1090202435919, -150661958906, 455905⟩,
       ⟨503934725366, -986720135877, 4756583⟩, ⟨-940445699062, -694202447637, 54776534⟩⟩
      (.node ⟨⟨1, -2, 0, -1, 0⟩,
        ⟨1096051360675, -9555649592, 69487⟩, ⟨1069851192428, -74737169013, 560219⟩,
        ⟨764214394606, -476948317642, 4526902⟩, ⟨-54960596660, 216363669074, 12243803⟩⟩
       (.node ⟨⟨1, -2, -1, 0, 0⟩,
         ⟨1095860898873, -19109430665, 53919⟩, ⟨1061534241725, -149039659429, 446683⟩,
         ⟨394281622060, -806139129182, 3878435⟩, ⟨-190259779909, -103326645005, 10022353⟩⟩
        (.node ⟨⟨0, 3, 1, 0, 0⟩,
          ⟨1106208618698, 28639323607, 70806⟩, ⟨1132617579186, 237942559944, 643098⟩,
          ⟨-141936270836, 1650797885554, 9560223⟩,
          ⟨22621062958737, 18524243770401, 1666668195⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨1, -2, 0, 1, 0⟩,
         ⟨1099209027416, -28458106830, 70582⟩, ⟨1076537808066, -226161209773, 613202⟩,
         ⟨-94549949585, -1099668576859, 6388761⟩,
         ⟨877114516809, -718263467060, 64829582⟩⟩ .leaf .leaf))
      (.node ⟨⟨1, 0, 0, -1, 0⟩,
        ⟨1099538115076, 9288879920, 26682⟩, ⟨1097526341049, 74286443521, 219760⟩,
        ⟨946301566326, 568088036616, 2112694⟩, ⟨-427995220744, -1049786822983, 23983493⟩⟩
       (.node ⟨⟨1, 0, -1, 0, 0⟩,
         ⟨1099511587626, -297139013, 10588⟩, ⟨1099509058155, -2377110279, 84793⟩,
         ⟨1099347175978, -19015948930, 683463⟩, ⟨1089003231062, -151650198112, 5786607⟩⟩
        (.node ⟨⟨1, -1, 0, 0, 0⟩,
          ⟨1099535564640, -9586025752, 26689⟩, ⟨1097363171071, -76659088064, 220012⟩,
          ⟨936335001374, -584369264361, 2123631⟩,
          ⟨-279112826711, 1098784926147, 23806837⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨1, 0, 0, 0, 0⟩,
         ⟨1101323660057, -148814357, 5307⟩, ⟨1114091208768, -1204316852, 42981⟩,
         ⟨1221667392471, -10565100748, 378497⟩,
         ⟨2548677171423, -176607162240, 6520229⟩⟩ .leaf .leaf))))
    (.node ⟨⟨2, -1, 1, 0, 0⟩,
      ⟨1103162714595, -9617648152, 37419⟩, ⟨1126659620519, -78705665866, 315654⟩,
      ⟨1156032514095, -721483089847, 3663867⟩, ⟨-1506919738353, 5932298834203, 179611831⟩⟩
     (.node ⟨⟨1, 2, 0, 1, 0⟩,
       ⟨1106539801937, 9348030057, 69582⟩, ⟨1154699461719, 78156225647, 599120⟩,
       ⟨1420566757640, 852801061689, 8218232⟩, ⟨-11038133141722, -27074336795177, 1602815663⟩⟩
      (.node ⟨⟨1, 2, -1, 0, 0⟩,
        ⟨1102849402987, 18635037207, 53891⟩, ⟨1117500003298, 151972969866, 465962⟩,
        ⟨633385549838, 1188963902442, 5763370⟩, ⟨-3992103512309, 3904060934237, 264031009⟩⟩
       (.node ⟨⟨1, 1, 0, 0, 0⟩,
         ⟨1103033402975, 9318408057, 26724⟩, ⟨1125750005655, 76196771876, 225049⟩,
         ⟨1159432856055, 696035976736, 2584367⟩, ⟨-2173538178755, -5331255201975, 121602431⟩⟩
        (.node ⟨⟨1, 0, 1, 0, 0⟩,
          ⟨1103138698769, 0, 10620⟩, ⟨1128865434866, 0, 86953⟩,
          ⟨1357496184158, 0, 836520⟩, ⟨5936222271504, 0, 29264376⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨1, 2, 0, -1, 0⟩,
         ⟨1102710944069, 28250568845, 70676⟩, ⟨1104720684461, 229589269387, 627331⟩,
         ⟨-92525534857, 1349144045021, 7781461⟩,
         ⟨4914882628979, 2998412749478, 317956803⟩⟩ .leaf .leaf))
      (.node ⟨⟨2, -1, 0, -1, 0⟩,
        ⟨1099643037054, -297174536, 52921⟩, ⟨1100561091291, -2379384743, 424131⟩,
        ⟨1107790436773, -19161996128, 3441588⟩, ⟨1157740272914, -161222241027, 30741863⟩⟩
       (.node ⟨⟨2, -1, -1, 0, 0⟩,
         ⟨1099532933899, -9883170885, 37367⟩, ⟨1097194871872, -79031374300, 308307⟩,
         ⟨926088344666, -600475686140, 2987556⟩, ⟨-124895284405, 1126780125213, 32860334⟩⟩
        (.node ⟨⟨1, 2, 1, 0, 0⟩,
          ⟨1106482391571, 18995534033, 53993⟩, ⟨1146994034525, 158510348543, 478128⟩,
          ⟨756495544698, 1481242210823, 7117751⟩,
          ⟨-24254394346747, 17903702392879, 1408207940⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨2, -1, 0, 1, 0⟩,
         ⟨1102971017046, -19233415662, 53922⟩, ⟨1117901044936, -156953571978, 467392⟩,
         ⟨596432595330, -1219452356235, 5829399⟩,
         ⟨-5216577602883, -2833028936281, 273036449⟩⟩ .leaf .leaf)))
     (.node ⟨⟨2, 1, 1, 0, 0⟩,
       ⟨1106672091607, 9349147638, 37468⟩, ⟨1155804302182, 78231007147, 322884⟩,
       ⟨1431477065047, 859350786744, 4458809⟩, ⟨-11734851574802, -28783247996063, 917444139⟩⟩
      (.node ⟨⟨2, 1, 0, -1, 0⟩,
        ⟨1102981251461, 18637265074, 53894⟩, ⟨1118569250553, 152118380771, 466377⟩,
        ⟨638250108999, 1198095442172, 5807252⟩, ⟨-4244082002321, 4150482242206, 280677975⟩⟩
       (.node ⟨⟨2, 1, -1, 0, 0⟩,
         ⟨1103035880962, 9020316956, 37396⟩, ⟨1125912109786, 73762756946, 314639⟩,
         ⟨1171297317943, 675879591042, 3598303⟩, ⟨-2888078606461, -4980517262842, 170362672⟩⟩
        (.node ⟨⟨2, 0, 0, 0, 0⟩,
          ⟨1103138658487, -298119216, 10621⟩, ⟨1128862796645, -2440572311, 87041⟩,
          ⟨1357293146132, -23477767321, 843679⟩,
          ⟨5879487829933, -818753765472, 31236144⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨2, 1, 0, 1, 0⟩,
         ⟨1106645392042, -299066897, 53254⟩, ⟨1157892300322, -2503333340, 446195⟩,
         ⟨1662990240103, -28765560232, 5166087⟩,
         ⟨29858490665111, -4157972984190, 792788897⟩⟩ .leaf .leaf))
      (.node ⟨⟨3, 0, 0, 1, 0⟩,
        ⟨1106666876813, -9947294454, 37488⟩, ⟨1155455232197, -83227890756, 323629⟩,
        ⟨1400900381924, -908343812769, 4504697⟩, ⟨-3424401866511, 30894264485362, 898059765⟩⟩
       (.node ⟨⟨3, 0, 0, -1, 0⟩,
         ⟨1103167751728, 9021395357, 37398⟩, ⟨1126989405907, 73833334676, 314919⟩,
         ⟨1180293173797, 681070514949, 3625700⟩, ⟨-3070371896745, -5294883657828, 181103907⟩⟩
        (.node ⟨⟨3, 0, -1, 0, 0⟩,
          ⟨1103138537638, -596238410, 21234⟩, ⟨1128854881983, -4881133212, 174172⟩,
          ⟨1356684092670, -46948511571, 1700726⟩,
          ⟨5710368960938, -1621857328068, 66145815⟩⟩ .leaf .leaf)
        .leaf)
       (.node ⟨⟨3, 0, 1, 0, 0⟩,
         ⟨1106777694335, -299102652, 21301⟩, ⟨1159000195759, -2505728589, 178630⟩,
         ⟨1675762420364, -28986487003, 2082091⟩,
          ⟨31743135505198, -4420421036744, 337094766⟩⟩ .leaf .leaf))))))

end Papers.arxiv_2605_14702

end

public section

namespace Papers.arxiv_2605_14702

private def sqrtDiscLit : CBall := ⟨21283304045008, -7979851617970, 3011096⟩
private def z1Lit : CBall := ⟨776295981936, -128265688092, 2110282⟩
private def z2Lit : CBall := ⟨-20507008063072, 7851585929878, 2110282⟩
private def shiftLit : CBall := ⟨-19730712081212, 3861660120907, 5779056⟩

private theorem sqrtDiscBall_eq : sqrtDiscBall = sqrtDiscLit := by decide
private theorem z1Ball_eq : z1Ball = z1Lit := by
  rw [z1Ball, sqrtDiscBall_eq]; decide
private theorem z2Ball_eq : z2Ball = z2Lit := by
  rw [z2Ball, sqrtDiscBall_eq]; decide
theorem r1Ball_eq : r1Ball = r1Lit := by
  rw [r1Ball, z1Ball_eq]; decide
theorem r2Ball_eq : r2Ball = r2Lit := by
  rw [r2Ball, z2Ball_eq]; decide
theorem nuBall_eq : nuBall = nuLit := by decide
theorem muBall_eq : muBall = muLit := by decide
private theorem shiftBall_eq : shiftBall = shiftLit := by
  rw [shiftBall, zBall, muBall_eq, nuBall_eq]; decide
theorem b1Ball_eq : b1Ball = b1Lit := by
  rw [b1Ball, shiftBall_eq, r1Ball_eq]; decide
theorem b2Ball_eq : b2Ball = b2Lit := by
  rw [b2Ball, shiftBall_eq, r2Ball_eq]; decide
theorem baseTree_ok : baseTree.ok baseEnvLit = true := by decide

end Papers.arxiv_2605_14702

end
