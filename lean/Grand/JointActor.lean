module

public import OAI.NumberTheory.Transcendence.Grand.Weight2Galois
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Orbit
public import OAI.NumberTheory.Transcendence.MixedTate.Actor.Reflection
public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
public import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Curves.GM.Galois
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Grand

open Complex IntermediateField Curves Analytic Series Matrix Function Filter
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoActor : CurveTopo := CurveTopo.assembled
local instance instPerfectActor : Curves.Perfect := Perfect.assembled
local instance instFreeLineActor : FreeLine := FreeLine.assembled
local instance instProGaloisActor : ProGalois := ProGalois.assembled
local instance instDriveClosureActor : Drive.Closure := Drive.assemblyStepClosure
local instance instCoverReadyActor : CoverReady False := CoverReadyQual.assembled

abbrev incQ : Q →+* ℂ := algebraMap Q ℂ

abbrev toGamma (s : GK Gieseking.K0) : Gamma :=
  Subgroup.inclusion (GK_antitone bot_le) s

/-! ## Replicated public `Chart` and `Middle` geometry from `MixedTate/Actor/Proof.lean` -/

structure Chart (A : Type) [CommRing A] [Algebra Q A] where
  point : Sol (RingHom.id Q) A
  b : PathBasis (Sol incQ A) Bool
  ω : Bool → KaehlerDifferential Q A
  basis : IsFormBasis ω

namespace Chart

variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)

abbrev o := F.point.extend incQ

def frame : PathFrame Q A Bool := ⟨F.point, F.point, F.b, F.ω, F.basis⟩

abbrev Ω := ProPath F.o F.o

theorem bound {n : ℕ} : Bound.fin n ≤ Bound.top := by simp

def series (p : F.Ω) : PowS ℤ_[2] := ofTrunc fun n _ => F.b.proBetti ℤ_[2] n p

theorem trunc_series (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.series p) = F.b.proBetti ℤ_[2] n p :=
  trunc_ofTrunc _ (fun _ _ _ _ => F.b.trunc_proBetti ..) _ _

def mag : F.Ω →* U ℤ_[2] :=
  MonoidHom.mk' (fun p => ⟨F.series p, by
    change aug _ = 1
    rw [← aug_trunc (bound (n := 0)), trunc_series, PathBasis.aug_proBetti]⟩) fun p q =>
  Subtype.ext (show F.series (q.trans p) = _ * _ from trunc_ext fun n _ => by
    rw [map_mul, trunc_series, trunc_series, trunc_series, PathBasis.proBetti_trans])

theorem trunc_mag (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.mag p).val = F.b.proBetti ℤ_[2] n p :=
  F.trunc_series n p

theorem continuous_mag : Continuous F.mag := by
  apply continuous_induced_rng.mpr
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [Function.comp_apply, trunc_mag]
  exact F.b.continuous_proBetti

theorem mag_gen (i) : F.mag (.of (F.b.gen F.o i)) = x i :=
  Subtype.ext (trunc_ext fun n _ => by rw [trunc_mag]; simp [x_val])

theorem mag_universal (f : F.Ω →* U ℤ_[2]) (hf : Continuous f) :
    ∃ a, ∀ p, runU a (F.mag p) = f p := by
  let a := fun i => f (.of (F.b.gen F.o i))
  refine ⟨a, fun p => ?_⟩
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_runU _).comp F.continuous_mag) hf
  | of p =>
    suffices e : ((runU a).comp F.mag).comp (ProPath.ofLoop _) = f.comp (ProPath.ofLoop _)
      from DFunLike.congr_fun e p
    apply F.b.hom_ext
    intro i
    change runU _ (F.mag (.of _)) = a i
    rw [mag_gen, runU_x]

theorem normalize (ell : Bool → F.Ω)
    (bij : Bijective (runU (F.mag ∘ ell))) :
    ∃ n : F.Ω →* U ℤ_[2], Continuous n ∧
      (∀ p, runU (F.mag ∘ ell) (n p) = F.mag p) ∧
      (∀ i, n (ell i) = x i) ∧
      (∀ f : F.Ω →* U ℤ_[2], Continuous f → ∀ p, runU (f ∘ ell) (n p) = f p) := by
  let e := MulEquiv.ofBijective _ bij
  refine ⟨e.symm.toMonoidHom.comp F.mag, ?_, fun _ => e.apply_symm_apply _,
    fun i => e.injective (Eq.trans (e.apply_symm_apply _) (runU_x (F.mag ∘ ell) i).symm), ?_⟩
  · have he : Continuous e.symm :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_runU _)).symm.continuous
    exact he.comp F.continuous_mag
  intro f hf p
  obtain ⟨a, ha⟩ := F.mag_universal f hf
  rw [show f ∘ ell = fun i => runU a ((F.mag ∘ ell) i) from funext fun i => (ha _).symm,
    ← runU_runU]
  change runU a (e (e.symm _)) = _
  rw [e.apply_symm_apply, ha]

variable [SmoothCurve Q A]

def hol (p : πpath F.o F.o) : U ℂ :=
  ⟨regularHolonomy F.ω .top p, by simp⟩

def C : Bool → U ℂ := fun i => F.hol (F.b.gen F.o i)

theorem trunc_compare (f : U ℂ) (n) :
    trunc (bound (n := n)) (runU F.C f).val =
    F.b.comparison n (oneForm incQ ∘ F.ω) F.o F.o (trunc bound f.val) := by
  rw [val_runU, send, trunc_subst, PathBasis.comparison, PathBasis.lift_self]
  simp [C, hol, regularHolonomy, PathBasis.liftLoop]

def realize (p : F.Ω) : U ℂ := runU F.C (carry emb (F.mag p))

theorem realize_of (p : πpath F.o F.o) :
    F.realize (.of p) = F.hol p :=
  Subtype.ext (trunc_ext fun n _ => by
    rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag,
      PathBasis.proBetti_of, PathBasis.map_betti, PathBasis.comparison_betti]
    simp [hol, regularHolonomy])

theorem change_bijective (m : LoopModel) (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t) :
    Bijective (runU (F.mag ∘ (fun i => .of (ell i)))) := by
  apply Leading.bijective _ isUnit_one
  intro i j
  have h := m.leading i j
  rw [← he, ← realize_of, realize, hl.run, val_carry, Series.map_apply] at h
  apply emb_injective
  apply mul_left_cancel₀ m.nz
  rw [Function.comp_apply, h]
  split <;> simp

theorem realize_coeff (n : ℕ) (p : F.Ω) :
    (trunc bound (F.realize p).val).coeff =
      (F.frame.vertex n).P.val *ᵥ (Series.map emb (F.b.proBetti ℤ_[2] n p)).coeff := by
  rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag, PathFrame.vertex_P]
  change _ = (F.b.compGL F.ω n F.o F.o).val *ᵥ _
  rw [F.b.compGL_val F.basis, toMatrix_mulVec]

abbrev gal (s : Gamma) : F.Ω ≃ₜ F.Ω :=
  ProPath.galK F.point F.point s

theorem gal_vector (n : ℕ) (p : πpath F.o F.o) (s : Gamma) :
    (Series.map emb (F.b.proBetti ℤ_[2] n (F.gal s (.of p)))).coeff =
      ((F.frame.vertex n).galC two s).val *ᵥ (F.b.betti ℂ n p).coeff := by
  have h := F.b.map_gal_proBetti n F.point F.point (ZHat.continuous_proj two) s (.of p)
  rw [PathBasis.proBetti_of] at h
  rw [← F.b.map_betti emb]
  funext w
  have coeff_map (u : TWords ℤ_[2] Bool n) :
      (Series.map emb u).coeff = emb ∘ u.coeff := by ext; simp
  simp only [coeff_map]
  rw [Function.comp_apply, gal]
  erw [← h, RingHom.map_mulVec]
  rfl

theorem arrows_loop (n : ℕ) (p : πpath F.o F.o) (s : Gamma)
    (G : Arithmetic.Graph) (h : Arrows (F.frame.vertex n) s G)
    (w : List Bool) (hw : w.length ≤ n) :
    G.edge ((F.hol p).val w) ((F.realize (F.gal s (.of p))).val w) := by
  let v : Word Bool n := ⟨w, hw⟩
  have e (q : F.Ω) :
      (F.realize q).val w =
        (trunc bound (F.realize q).val).coeff v :=
    by rw [coeff_eq, trunc_apply _ _ v.isLe]
  rw [← realize_of, e, e, realize_coeff, realize_coeff, PathBasis.proBetti_of,
    PathBasis.map_betti, gal_vector, mulVec_mulVec]
  refine G.sum _ fun j => G.mul (h _ _) ?_
  rw [← F.b.map_betti (Int.castRingHom ℂ)]
  simpa only [coeff_eq, Series.map_apply, Int.coe_castRingHom] using G.int ((F.b.betti ℤ n p).coeff j)

end Chart

namespace Middle

open Curves.Tangent

theorem real (w) : conj (associator w) = associator w := by
  have h : associator w ∈ hoffSpan ℝ w.length := by
    rw [← associator_kz.spanning ℝ]; exact coeff_mem rfl
  unfold hoffSpan at h
  generalize associator w = z at *
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨_, rfl⟩ := hx; simp [hoffman]
  | zero => simp
  | add => simp_all
  | smul => simp_all

abbrev half : ℝ := 1/2

theorem hhalf : half ∈ Set.Ioo 0 1 := by norm_num [half, Set.mem_Ioo]

abbrev mid : poleDomain (liPole 1) := ⟨half, clear_one half hhalf⟩

theorem slit_mid (i) : (mid : ℂ) ∈ slit (liPole 1) (liPole 1 i) := by
  cases i
  · simpa [mid] using clear_one.slit_zero hhalf
  · simpa [mid] using clear_one.slit_one hhalf

def B (i : Bool) : U ℂ :=
  ⟨frame (liPole 1) (liPole 1 i) mid (Real.log half), aug_frame _ _ (slit_mid i) _⟩

theorem B_A : ((B true)⁻¹ * B false).val = associator := by
  have h1 : MixedTate.Hoffman.associator = straight (liPole 1) := rfl
  have h2 : straight (liPole 1) =
      Ring.inverse (backward (liPole 1) half) * forward (liPole 1) half := rfl
  have h3 : backward (liPole 1) half =
      frame (liPole 1) 1 (half : ℂ) (Real.log (1 - half)) := rfl
  have h4 : forward (liPole 1) half =
      frame (liPole 1) 0 (half : ℂ) (Real.log half) := rfl
  rw [h1, h2, h3, h4, show 1 - half = half by norm_num [half]]
  simp [B, half]

def model : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L i := B i * circ period i * (B i)⁻¹
  B := B
  inter i := by rw [inv_mul_cancel_right]
  norm i j k := by
    have h : axis i ((B true)⁻¹ * B false) = axis i 1 := by
      apply axis_eq
      intro n
      cases n with
      | zero =>
        have nil (u : U ℂ) : u.val [] = 1 := u.property
        exact (nil _).trans (nil _).symm
      | succ n => rw [B_A, associator_kz.replicate i (by omega)]; simp [List.replicate_succ]
    rw [map_one, map_mul, map_inv, inv_mul_eq_one] at h
    cases j <;> cases k <;> simp [h]

theorem mid_loop (p : Bool ↪ ℂ) (hp : p = liPole 1)
    (z : poleDomain p) (hz : (z : ℂ) = half) (i) :
    ∃ γ : πpath z z, poleHolonomy p .top γ = (model.L i).val := by
  subst p
  obtain rfl : z = mid := Subtype.ext hz
  let p := liPole (1 : ℂˣ)
  let t : Endpoint ℂ := (p i, if i then -1 else 1)
  let w : ℂ := Real.log half
  have he : (mid:ℂ) - t.1 = Complex.exp w * t.2 := by
    rw [show Complex.exp w = half by rw [← Complex.ofReal_exp, Real.exp_log hhalf.1]]
    cases i <;> norm_num [mid, t, p, half]
  let a : Anchor p t := ⟨mid, w, slit_mid i, .inr he⟩
  let b : Anchor p t := ⟨mid, w + period, slit_mid i,
    .inr (by rwa [Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one])⟩
  obtain ⟨γ, hγ⟩ := a.transport b
  refine ⟨γ, a.unit.mul_right_cancel ?_⟩
  erw [← hγ]
  change frame p (p i) mid (w + period) = (model.L i * model.B i).val
  rw [frame_add, residue_eq_X _ _ i rfl, ← model.inter]
  rfl

def poles : Bool ↪ Q :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> simp⟩

abbrev line := poleLine poles

theorem poles_ok : poleMap poles incQ = liPole 1 := by
  ext i
  cases i
  · change incQ (0 : Q) = 0
    exact map_zero incQ
  · change incQ (1 : Q) = ((1 : ℂˣ) : ℂ)⁻¹
    simp

end Middle

/-! ## Explicit `cyclo` scaling and 3-way `Gieseking.K0` specialization graph -/

def cyclo : Gamma →* ℤ_[2] :=
  (Units.coeHom _).comp ((Arith.Local.cycQ 2).comp (GK Q).subtype)

theorem bar_not_mem_GK_Gieseking : bar.val ∉ GK Gieseking.K0 := by
  intro hmem
  let iq : qbar := ⟨Complex.I, Gieseking.isIntegral_I⟩
  have hiq : iq ∈ qPart Gieseking.K0 := Gieseking.I_mem_K0
  have hfix : bar.val iq = iq := ((qPart Gieseking.K0).mem_fixingSubgroup_iff bar.val).mp hmem iq hiq
  have h1 : ((bar.val iq : qbar) : ℂ) = Complex.I := congrArg Subtype.val hfix
  have h2 : ((bar.val iq : qbar) : ℂ) = -Complex.I := by
    change ((galRes barGal iq : qbar) : ℂ) = -Complex.I
    rw [coe_galRes]
    exact Complex.conj_I
  rw [h2] at h1
  have hI0 : Complex.I = 0 := by linear_combination -h1 / 2
  exact Complex.I_ne_zero hI0

theorem tate_vertex_cyclo :
    ∃ V : Drive.Vertex Q (Word Unit 1), Primed V ∧
      ∀ (s : Gamma) (G : Arithmetic.Graph), Arrows V s G →
        G.edge period (emb (cyclo s) * period) := by
  let L : PadicLogarithms.LogData Q Unit := {
    alpha := fun _ => 1
    mem := fun _ => Q.one_mem
    ell := fun _ => 0
    exp_ell := by simp
  }
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame L () (by intro; rfl)
  refine ⟨F.vertex 1, primed_cover (Cover.unit (GM.line Q)) F 1, ?_⟩
  intro s G h
  have cyc : ZHat.proj Arithmetic.two (((F.vertex 1).gal s).val GM.letter GM.letter) = cyclo s := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (Arith.Local.cycQ 2 s.val).val
    erw [← RingHom.comp_apply, ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj Arithmetic.two)),
      Arith.Local.cycQ_toZModPow]
    erw [← GeneralLinearGroup.map_apply, hg]
    simp
  have edge := h GM.letter GM.letter
  rw [hp, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single GM.letter] at edge
  · rw [GM.matrix_apply, Drive.Vertex.galC_apply, GeneralLinearGroup.map_apply,
      RingHom.comp_apply, cyc, mul_comm] at edge
    exact edge
  · intro i _ hi
    cases i using GM.casesWord
    · exact absurd rfl hi
    · simp [GM.matrix_apply, L]
  · simp

theorem exists_cyclo_five : ∃ g : Gamma, cyclo g = 5 := by
  have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  obtain ⟨s, hs⟩ := Arith.Local.cycQ_surjective 2 h.unit
  refine ⟨gamma s, ?_⟩
  change (Arith.Local.cycQ 2 s).val = 5
  rw [hs, h.unit_spec]
  norm_num

/-- Graph of a qualitative de Rham specialization over `Gieseking.K0`. -/
def graphOfVertexK0 {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex Gieseking.K0 ι) (hV : V.Ready False) (hc : Continuous V.gal)
    (s : GK Gieseking.K0) : Arithmetic.Graph where
  edge a b := ∃ f : MvPolynomial (ι × ι) Gieseking.K0,
    MvPolynomial.aeval (fun i => V.P.val i.1 i.2) f = a ∧
    MvPolynomial.aeval (fun i => (V.P * V.galC two s).val i.1 i.2) f = b
  rat q := ⟨MvPolynomial.C (algebraMap ℚ Gieseking.K0 q), by simp⟩
  add := by
    rintro _ _ _ _ ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩
    exact ⟨f + g, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩
    exact ⟨f * g, by simp⟩
  eq_zero := by
    rintro _ ⟨f, hf, rfl⟩
    exact LoopD.DQual.assembled V hV hc f hf two emb s

lemma graphOfVertexK0_K0 {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex Gieseking.K0 ι) (hV : V.Ready False) (hc : Continuous V.gal)
    (s : GK Gieseking.K0) (c : Gieseking.K0) :
    (graphOfVertexK0 V hV hc s).edge (c : ℂ) (c : ℂ) :=
  ⟨MvPolynomial.C c, by simp, by simp⟩

lemma graphOfVertexK0_arrows {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex Gieseking.K0 ι) (hV : V.Ready False) (hc : Continuous V.gal)
    (s : GK Gieseking.K0) :
    Arrows V s (graphOfVertexK0 V hV hc s) :=
  fun i j => ⟨MvPolynomial.X (i, j), by simp, by simp [show two = Arithmetic.two from rfl]⟩

lemma eventual_K0 {G : ℕ → Arithmetic.Graph}
    (hG : ∀ n (c : Gieseking.K0), (G n).edge (c : ℂ) (c : ℂ)) (c : Gieseking.K0) :
    (Arithmetic.Graph.eventual G).edge (c : ℂ) (c : ℂ) :=
  Filter.Eventually.of_forall fun n => hG n c

lemma frac_K0 {g : Arithmetic.Graph}
    (hg : ∀ c : Gieseking.K0, g.edge (c : ℂ) (c : ℂ)) (c : Gieseking.K0) :
    g.frac.edge (c : ℂ) (c : ℂ) :=
  g.to_frac (hg c)

lemma mv_K0 {G : Arithmetic.Graph} (hK0 : ∀ c : Gieseking.K0, G.edge (c : ℂ) (c : ℂ))
    {ι : Type*} {v w : ι → ℂ} (hvw : ∀ i, G.edge (v i) (w i))
    (p : MvPolynomial ι Gieseking.K0) :
    G.edge (MvPolynomial.aeval v p) (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hK0 c
  | add _ _ ih jh => simpa using G.add ih jh
  | mul_X _ i ih => simpa using G.mul ih (hvw i)

/-- Bundle of a concrete Hoffman actor at prime `2` together with joint
`Gieseking.K0` / `V_joint` transfer on the kernel of `V_joint.galC two`. -/
structure JointHoffmanActor where
  a : Actor associator Gamma
  chi_eq : a.χ = cyclo
  Z_joint_rel (s : GK Gieseking.K0)
      (hV : Joint.V_joint.galC two s = 1)
      (hχ : a.χ (toGamma s) = 1)
      (p : MvPolynomial (Fin 4 ⊕ List Bool) ℚ) :
      MvPolynomial.aeval
        (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] associator) p = 0 →
      MvPolynomial.aeval
        (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
          (a.Z (toGamma s))) p = 0

structure JointSwitchBundle where
  g_elt : Gamma
  hg_five : cyclo g_elt = 5
  hbar_neg : cyclo bar = -1
  z_fn : Gamma → Bool → U ℤ_[2]
  hcont_z : Continuous z_fn
  hzone : z_fn 1 = x
  hzmul : ∀ s t : Gamma, z_fn (s * t) = fun i => runU (z_fn s) (z_fn t i)
  H_joint : GK Gieseking.K0 → Arithmetic.Graph
  hH_K0 : ∀ (s : GK Gieseking.K0) (c : Gieseking.K0), (H_joint s).edge (c : ℂ) (c : ℂ)
  hH_Vjoint : ∀ s : GK Gieseking.K0, Arrows Joint.V_joint s (H_joint s)
  G_of : Gamma → Arithmetic.Graph
  hG_eq : ∀ s : GK Gieseking.K0, G_of (toGamma s) = H_joint s
  hswitch_of : ∀ γ : Gamma, Middle.model.Switch emb (G_of γ) (cyclo γ) (z_fn γ)
  hconj_of : ∀ γ : Gamma, γ = bar → (G_of γ).Conjugates

def mkJointSwitchBundle : JointSwitchBundle := by
  classical
  -- Step 1: Chart and Middle setup (identical to Actor/Proof.lean:Middle.build)
  choose b hb using poleLine_normal Middle.poles incQ
  let z0 : poleDomain (poleMap Middle.poles incQ) :=
    ⟨Middle.half, Middle.poles_ok.symm ▸ Middle.mid.property⟩
  choose point hpoint using exists_polePt Middle.poles (z := z0)
    ⟨1/2, by rw [map_div₀, map_one, map_ofNat]; simp [z0, Middle.half]⟩
  let F : Chart Middle.line.R := ⟨point, b, poleDlog Middle.poles, poleDlog_basis Middle.poles incQ⟩
  have hmid : ((poleEquiv Middle.poles incQ F.o) : ℂ) = Middle.half :=
    congrArg Subtype.val hpoint
  have loop_ex (i) : ∃ p : πpath F.o F.o, F.hol p = Middle.model.L i := by
    obtain ⟨γ, hγ⟩ := Middle.mid_loop _ Middle.poles_ok _ hmid i
    obtain ⟨p, rfl⟩ := (PathBasis.viaHomeo (poleEquiv Middle.poles incQ) F.o F.o).surjective γ
    exact ⟨p, Subtype.ext ((poleHolonomy_map Middle.poles p .top).symm.trans hγ)⟩
  let ell : Bool → πpath F.o F.o := fun i => (loop_ex i).choose
  have hell : ∀ i, F.hol (ell i) = Middle.model.L i := fun i => (loop_ex i).choose_spec
  have hl : Leading F.C Middle.model.t := by
    intro i j
    change regularHolonomy (poleDlog Middle.poles) .top (b.gen F.o i) [j] = _
    rw [regularHolonomy_apply _ _ (by trivial)]
    simp only [@eq_comm _ i j]
    exact hb F.o j i
  let p_loops : Bool → F.Ω := fun i => .of (ell i)
  choose u hu_spec using
    F.normalize p_loops (F.change_bijective Middle.model ell hell hl)
  have cont_u := hu_spec.1
  have norm_u := hu_spec.2.1
  have xu := hu_spec.2.2.1
  have univ_u := hu_spec.2.2.2
  have hrealize_eq (q : F.Ω) :
      runU Middle.model.L (carry emb (u q)) = F.realize q := by
    rw [Chart.realize, ← norm_u, carry_runU, runU_runU]
    congr 2
    funext i
    rw [← hell, ← F.realize_of]; rfl
  let z_fn : Gamma → Bool → U ℤ_[2] := fun s i => u (F.gal s (p_loops i))
  have hcont_z : Continuous z_fn :=
    continuous_pi fun i => cont_u.comp (ProPath.continuous_galK _ _ continuous_id continuous_const)
  have hzone : z_fn 1 = x := by
    simpa [z_fn, Chart.gal] using funext xu
  have hzmul (s t : Gamma) : z_fn (s * t) = fun i => runU (z_fn s) (z_fn t i) := by
    let f : F.Ω →* U ℤ_[2] := u.comp (MonoidHom.mk' (F.gal s)
      fun a b => ProPath.galK_trans _ _ _ _ b a)
    funext i
    dsimp [z_fn]
    rw [Chart.gal, ProPath.galK_mul]
    exact (univ_u f (cont_u.comp (F.gal s).continuous) (F.gal t (p_loops i))).symm
  -- Step 2: Tate vertex for `cyclo` and `a.g`
  let T_ex := tate_vertex_cyclo
  let V_tate : Drive.Vertex Q (Word Unit 1) := T_ex.choose
  have hT_primed : Primed V_tate := T_ex.choose_spec.1
  have hT_spec : ∀ (s : Gamma) (G : Arithmetic.Graph), Arrows V_tate s G →
      G.edge period (emb (cyclo s) * period) := T_ex.choose_spec.2
  have hg_ex := exists_cyclo_five
  let g_elt : Gamma := hg_ex.choose
  have hg_five : cyclo g_elt = 5 := hg_ex.choose_spec
  have hbar_neg : cyclo bar = -1 := by
    have e : conj period = emb (cyclo bar) * period :=
      hT_spec bar Arithmetic.Graph.starGraph hT_primed.reflection.1
    apply emb_injective
    apply mul_right_cancel₀ (show period ≠ 0 from tatePeriod_ne_zero)
    rw [← e]
    simp [period, map_ofNat]
  -- Step 3: 3-way joint graph over `Gieseking.K0` vs standard transfer graph
  let hq_le : Q ≤ Gieseking.K0 := bot_le
  let hp_frame := primed_cover (Cover.unit Middle.line) F.frame
  let V_all (n : ℕ) :=
    ((F.frame.vertex n).baseChange hq_le).sum ((V_tate.baseChange hq_le).sum Joint.V_joint)
  have hReady_all (n : ℕ) : (V_all n).Ready False :=
    Drive.Vertex.Ready.sum
      ((hp_frame n).dense_ready Gieseking.K0 Gieseking.dense_K0)
      (Drive.Vertex.Ready.sum
        (hT_primed.dense_ready Gieseking.K0 Gieseking.dense_K0)
        Joint.hReady_joint)
  have hCont_all (n : ℕ) : Continuous (V_all n).gal :=
    Drive.Vertex.continuous_gal_sum
      (Drive.Vertex.continuous_gal_baseChange (hp_frame n).cont hq_le)
      (Drive.Vertex.continuous_gal_sum
        (Drive.Vertex.continuous_gal_baseChange hT_primed.cont hq_le)
        Joint.hCont_joint)
  let H_joint (s : GK Gieseking.K0) : Arithmetic.Graph :=
    (Arithmetic.Graph.eventual (fun n => graphOfVertexK0 (V_all n) (hReady_all n) (hCont_all n) s)).frac
  have hH_K0 (s : GK Gieseking.K0) (c : Gieseking.K0) :
      (H_joint s).edge (c : ℂ) (c : ℂ) :=
    frac_K0 (eventual_K0 fun n => graphOfVertexK0_K0 (V_all n) (hReady_all n) (hCont_all n) s) c
  have hH_Vjoint (s : GK Gieseking.K0) : Arrows Joint.V_joint s (H_joint s) := by
    intro i j
    refine Arithmetic.Graph.to_frac _ (Filter.Eventually.of_forall fun n => ?_)
    have ha := graphOfVertexK0_arrows (V_all n) (hReady_all n) (hCont_all n) s
      (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
    simpa [V_all, Drive.Vertex.sum_P, Drive.Vertex.sum_galC, ← map_mul] using ha
  have hH_switch (s : GK Gieseking.K0) :
      Middle.model.Switch emb (H_joint s) (cyclo (toGamma s)) (z_fn (toGamma s)) := by
    have hT_arr : ∀ n, Arrows V_tate (toGamma s)
        (graphOfVertexK0 (V_all n) (hReady_all n) (hCont_all n) s) := by
      intro n i j
      have ha := graphOfVertexK0_arrows (V_all n) (hReady_all n) (hCont_all n) s
        (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      simpa [V_all, Drive.Vertex.sum_P, Drive.Vertex.sum_galC, Drive.Vertex.baseChange_P,
        Drive.Vertex.baseChange_gal, toGamma, ← map_mul] using ha
    have hF_arr : ∀ n, Arrows (F.frame.vertex n) (toGamma s)
        (graphOfVertexK0 (V_all n) (hReady_all n) (hCont_all n) s) := by
      intro n i j
      have ha := graphOfVertexK0_arrows (V_all n) (hReady_all n) (hCont_all n) s
        (Sum.inl i) (Sum.inl j)
      simpa [V_all, Drive.Vertex.sum_P, Drive.Vertex.sum_galC, Drive.Vertex.baseChange_P,
        Drive.Vertex.baseChange_gal, toGamma, ← map_mul] using ha
    have ht0 : (Arithmetic.Graph.eventual
        (fun n => graphOfVertexK0 (V_all n) (hReady_all n) (hCont_all n) s)).edge
          Middle.model.t (emb (cyclo (toGamma s)) * Middle.model.t) :=
      Filter.Eventually.of_forall fun n => hT_spec _ _ (hT_arr n)
    have ht : (H_joint s).edge Middle.model.t (emb (cyclo (toGamma s)) * Middle.model.t) :=
      Arithmetic.Graph.to_frac _ ht0
    have unit_c : IsUnit (cyclo (toGamma s)) := (Group.isUnit _).map cyclo
    refine ⟨emb_injective, unit_c, ht,
      Arithmetic.Graph.inv_frac _ ht0 Middle.model.nz
        (mul_ne_zero (unit_c.map emb).ne_zero Middle.model.nz), fun i w => ?_⟩
    rw [hrealize_eq, ← hell i]
    refine Arithmetic.Graph.to_frac _ <| (Filter.eventually_ge_atTop w.length).mono fun n hw =>
      F.arrows_loop n (ell i) (toGamma s) _ (hF_arr n) w hw
  let std_switch (γ : Gamma) :
      ∃ G : Arithmetic.Graph, Middle.model.Switch emb G (cyclo γ) (z_fn γ) ∧
        (γ = bar → G.Conjugates) := by
    choose G arrows t barG using fun n =>
      primed_transfer (hp_frame n) hT_primed LoopD.DQual.assembled γ
    let H := Arithmetic.Graph.eventual G
    have ht : H.edge Middle.model.t (emb (cyclo γ) * Middle.model.t) :=
      Filter.Eventually.of_forall fun n => hT_spec γ (G n) (t n)
    have unit_c : IsUnit (cyclo γ) := (Group.isUnit γ).map cyclo
    refine ⟨H.frac, ⟨emb_injective, unit_c, H.to_frac ht,
      H.inv_frac ht Middle.model.nz (mul_ne_zero (unit_c.map emb).ne_zero Middle.model.nz), ?_⟩,
      fun hs z => H.to_frac (Filter.Eventually.of_forall fun n => barG n hs z)⟩
    intro i
    rw [hrealize_eq, ← hell i]
    exact fun w => H.to_frac <| (Filter.eventually_ge_atTop w.length).mono fun n hw =>
      F.arrows_loop n (ell i) γ _ (arrows n) w hw
  -- Choose joint graph when γ ∈ GK Gieseking.K0, standard graph otherwise
  let G_of : Gamma → Arithmetic.Graph := fun γ =>
    if hγ : γ.val ∈ GK Gieseking.K0 then H_joint ⟨γ.val, hγ⟩ else (std_switch γ).choose
  have hswitch_of (γ : Gamma) : Middle.model.Switch emb (G_of γ) (cyclo γ) (z_fn γ) := by
    dsimp [G_of]
    split_ifs with hγ
    · have hge : toGamma ⟨γ.val, hγ⟩ = γ := Subtype.eta _ _
      simpa [hge] using hH_switch ⟨γ.val, hγ⟩
    · exact (std_switch γ).choose_spec.1
  have hconj_of (γ : Gamma) : γ = bar → (G_of γ).Conjugates := by
    intro hbar
    dsimp [G_of]
    split_ifs with hγ
    · exfalso
      rw [hbar] at hγ
      exact bar_not_mem_GK_Gieseking hγ
    · exact (std_switch γ).choose_spec.2 hbar
  refine ⟨g_elt, hg_five, hbar_neg, z_fn, hcont_z, hzone, hzmul,
    H_joint, hH_K0, hH_Vjoint, G_of,
    fun s => by dsimp [G_of]; split_ifs with h; rfl; exact absurd s.2 h,
    hswitch_of, hconj_of⟩

structure JointActorCore (B : JointSwitchBundle) where
  hU : Gamma → U ℤ_[2]
  ht : ∀ γ : Gamma,
    (B.G_of γ).Twin Middle.model.A (Middle.model.A * Middle.model.psiU (carry emb (hU γ)))
  hpsi : ∀ γ : Gamma,
    (Middle.model.A * Middle.model.psiU (carry emb (hU γ))).val =
      MixedTate.Hoffman.associator * Middle.model.psi (Series.map emb (hU γ).val)
  act : Actor MixedTate.Hoffman.associator Gamma
  chi_eq : act.χ = cyclo
  h_eq : act.h = fun γ => (hU γ).val
  iota_eq : act.ι = emb
  psi_eq : act.ψ = Middle.model.psi

def mkJointActorCore (B : JointSwitchBundle) : JointActorCore B := by
  classical
  -- Step 4: Construct the concrete `Actor associator Gamma` mirroring `LoopModel.actor`
  choose d hd ht using fun γ => (B.hswitch_of γ).displacement
  have hu (γ : Gamma) := (B.hswitch_of γ).diag_unit
  have cont_d : Continuous d := solution_continuous hd hu B.hcont_z
  have done : d 1 = fun _ => 1 := (hd 1).unique (by rw [B.hzone]; exact .one) (hu 1)
  have dmul (s t : Gamma) : d (s * t) = fun i => runU (B.z_fn s) (d t i) * d s i :=
    (hd _).unique (by rw [B.hzmul]; exact (hd s).comp (hd t)) (hu (s * t))
  let hU (γ : Gamma) : U ℤ_[2] := (d γ true)⁻¹ * d γ false
  have hc' : hU bar = 1 := by
    have eq : (B.G_of bar).Twin Middle.model.A Middle.model.A := by
      intro w
      have hA : Middle.model.A.val = MixedTate.Hoffman.associator := Middle.B_A
      have hc0 := B.hconj_of bar rfl (Middle.model.A.val w)
      rw [hA, Middle.real] at hc0
      exact hA ▸ hc0
    apply carry_inj (B.hswitch_of bar).inj
    rw [map_one]
    exact Middle.model.psiU_eq_one _ (mul_eq_left.mp ((ht bar).uniq eq))
  let φ (γ : Gamma) := (ad (d γ false)⁻¹).comp (send (B.z_fn γ))
  let f (γ : Gamma) (u₀ : U ℤ_[2]) : U ℤ_[2] := (d γ false)⁻¹ * runU (B.z_fn γ) u₀ * d γ false
  have fval (γ : Gamma) (u₀ : U ℤ_[2]) : φ γ u₀.val = (f γ u₀).val := by
    unfold φ
    rw [AlgHom.comp_apply, ad_apply, inv_inv]
    rfl
  have ff (γ : Gamma) : f γ (x false) = dia (B.z_fn γ) false := by
    unfold f
    rw [runU_x, mul_assoc, ← (hd γ).inter, inv_mul_cancel_left]
  have ft (γ : Gamma) : hU γ * f γ (x true) = dia (B.z_fn γ) true * hU γ := by
    unfold hU f
    rw [runU_x]
    apply mul_left_cancel (a := d γ true)
    rw [← mul_assoc (d γ true) (dia _ _), (hd γ).inter]
    simp [mul_assoc]
  have fc (i : Bool) : f bar (x i) = (x i)⁻¹ := by
    have fdiag : f bar (x i) = dia (B.z_fn bar) i := by
      cases i
      · exact ff bar
      · simpa [hc'] using ft bar
    rw [fdiag, (B.hswitch_of bar).diag_int (-1) (by simpa using B.hbar_neg),
      _root_.zpow_neg, zpow_one]
  have hp_pow (γ : Gamma) (n : ℕ) (hn : cyclo γ = n) :
      φ γ (1 + X false) = (1 + X false) ^ n ∧
        (hU γ).val * φ γ (1 + X true) = (1 + X true) ^ n * (hU γ).val := by
    have e' (i) : dia (B.z_fn γ) i = x i ^ n := by
      simpa using (B.hswitch_of γ).diag_int n (by simpa) i
    constructor
    · rw [← x_val, fval, ff, e']
      rfl
    · rw [← x_val, fval]
      exact congrArg Subtype.val ((ft γ).trans (congrArg (· * hU γ) (e' true)))
  have hcont_h : ∀ w : List Bool, Continuous fun γ => (hU γ).val w := by
    intro w
    have : Continuous hU := by unfold hU; fun_prop
    exact (continuous_get w).comp this.subtype_val
  have hh_mul (s t : Gamma) :
      (hU (s * t)).val = (hU s).val * φ s (hU t).val := by
    rw [fval]
    have e' : hU (s * t) = hU s * f s (hU t) := by
      simp [hU, dmul, f, mul_assoc]
    exact congrArg Subtype.val e'
  have hpsi (γ : Gamma) :
      (Middle.model.A * Middle.model.psiU (carry emb (hU γ))).val =
        MixedTate.Hoffman.associator * Middle.model.psi (Series.map emb (hU γ).val) := by
    change Middle.model.A.val * (Middle.model.psiU (carry emb (hU γ))).val = _
    rw [← Middle.B_A, ← val_carry, ← Middle.model.val_psiU]
    rfl
  have htransfer (γ : Gamma) (p : MvPolynomial (Option (List Bool)) ℚ)
      (hp : MvPolynomial.aeval (tuple MixedTate.Hoffman.associator period) p = 0) :
      MvPolynomial.aeval (tuple (MixedTate.Hoffman.associator * Middle.model.psi (Series.map emb (hU γ).val))
        (emb (cyclo γ) * period)) p = 0 := by
    rw [← hpsi γ]
    apply (B.G_of γ).eq_zero
    rw [← hp]
    apply (B.G_of γ).mv
    rintro (_ | w)
    · exact (B.hswitch_of γ).t
    · have htw := ht γ w
      have hA : Middle.model.A.val = MixedTate.Hoffman.associator := Middle.B_A
      change (B.G_of γ).edge (Middle.model.A.val w)
        ((Middle.model.A * Middle.model.psiU (carry emb (hU γ))).val w) at htw
      rw [hA] at htw
      exact htw
  let act : Actor MixedTate.Hoffman.associator Gamma := {
    kz := associator_kz
    compact := inferInstance
    ι := emb
    injective := (B.hswitch_of bar).inj
    χ := cyclo
    c := bar
    g := B.g_elt
    χ_c := B.hbar_neg
    χ_g := B.hg_five
    continuous_χ := Units.continuous_val.comp ((Arith.Local.continuous_cycQ 2).comp continuous_subtype_val)
    h := fun γ => (hU γ).val
    φ := φ
    continuous_h := hcont_h
    aug_h := fun γ => aug_principal _
    h_one := by simp [hU, done]
    h_mul := hh_mul
    h_c := by rw [hc']; rfl
    aug_φ := by simp [φ]
    φ_ker := fun {γ} kγ => by simpa using hp_pow γ 1 (by simpa)
    φ_g := hp_pow B.g_elt 5 (by simpa using B.hg_five)
    φ_c := fun i => by
      rw [← x_val, fval, fc]
      exact congrArg Subtype.val (mul_inv_cancel (x i))
    ψ := Middle.model.psi
    aug_ψ := Middle.model.aug_psi
    ψ_X := by
      rw [← x_val, ← Middle.model.val_psiU, Middle.model.psiU_false]
      rfl
    ψ_Y := by
      have hA : Middle.model.A.val = MixedTate.Hoffman.associator := Middle.B_A
      rw [← hA, ← x_val, ← Middle.model.val_psiU]
      exact congrArg Subtype.val Middle.model.psiU_true
    transfer := htransfer
  }
  exact ⟨hU, ht, hpsi, act, rfl, rfl, rfl, rfl⟩

private lemma joint_const_of_eq {G : Arithmetic.Graph}
    (hK0 : ∀ c : Gieseking.K0, G.edge (c : ℂ) (c : ℂ))
    {ι : Type*} {v : ι → ℂ} (hvw : ∀ i, G.edge (v i) (v i))
    (Q : MvPolynomial ι Gieseking.K0) {z : ℂ}
    (hz : MvPolynomial.aeval v Q = z) :
    G.edge z z := by
  rw [← hz]
  exact mv_K0 hK0 hvw Q

private lemma joint_consts_edge (B : JointSwitchBundle)
    (s : GK Gieseking.K0) (hV : Joint.V_joint.galC two s = 1) :
    (B.H_joint s).edge (Real.pi : ℂ) (Real.pi : ℂ) ∧
    (B.H_joint s).edge (Real.log 2 : ℂ) (Real.log 2 : ℂ) ∧
    (B.H_joint s).edge (Catalan.catalanConstant : ℂ) (Catalan.catalanConstant : ℂ) ∧
    (B.H_joint s).edge (Gieseking.giesekingConstant : ℂ) (Gieseking.giesekingConstant : ℂ) := by
  have hV' : Joint.V_joint.galC Arithmetic.two s = 1 := by
    rw [show Arithmetic.two = two from rfl]; exact hV
  have hP : ∀ i : Joint.JointIdx,
      (B.H_joint s).edge (Joint.V_joint.P.val i.1 i.2) (Joint.V_joint.P.val i.1 i.2) := by
    intro i
    have ha := B.hH_Vjoint s i.1 i.2
    rw [hV', mul_one] at ha
    exact ha
  obtain ⟨hCat, hGies, hPi, hLog2⟩ := Joint.aeval_J_VP
  exact ⟨joint_const_of_eq (B.hH_K0 s) hP Joint.J_pi hPi,
    joint_const_of_eq (B.hH_K0 s) hP Joint.J_log2 hLog2,
    joint_const_of_eq (B.hH_K0 s) hP Joint.J_Cat hCat,
    joint_const_of_eq (B.hH_K0 s) hP Joint.J_Gies hGies⟩

private lemma joint_Z_edge (B : JointSwitchBundle) (C : JointActorCore B)
    (s : GK Gieseking.K0) (w : List Bool) :
    (B.H_joint s).edge (MixedTate.Hoffman.associator w) (C.act.Z (toGamma s) w) := by
  have htw := C.ht (toGamma s) w
  rw [B.hG_eq s] at htw
  change (B.H_joint s).edge (Middle.model.A.val w)
    ((Middle.model.A * Middle.model.psiU (carry emb (C.hU (toGamma s)))).val w) at htw
  have hlhs : Middle.model.A.val w = MixedTate.Hoffman.associator w := by
    have hA : Middle.model.A.val = MixedTate.Hoffman.associator := Middle.B_A
    rw [hA]
  have hrhs : (Middle.model.A * Middle.model.psiU (carry emb (C.hU (toGamma s)))).val w =
      C.act.Z (toGamma s) w := by
    have hmap : C.act.Z (toGamma s) =
        MixedTate.Hoffman.associator * C.act.ψ (1 + C.act.Δ C.act.ι (toGamma s)) := rfl
    rw [hmap, ← Actor.map_h, C.psi_eq, C.iota_eq, C.h_eq]
    exact congrFun (congrArg Series.get (C.hpsi (toGamma s))) w
  rwa [← hlhs, ← hrhs]

theorem joint_Z_rel (B : JointSwitchBundle) (C : JointActorCore B)
    (s : GK Gieseking.K0)
    (hV : Joint.V_joint.galC two s = 1)
    (_hχ : C.act.χ (toGamma s) = 1)
    (p : MvPolynomial (Fin 4 ⊕ List Bool) ℚ)
    (hp0 : MvPolynomial.aeval
      (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ),
        (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        MixedTate.Hoffman.associator) p = 0) :
    MvPolynomial.aeval
      (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ),
        (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        (C.act.Z (toGamma s))) p = 0 := by
  obtain ⟨hPi_edge, hLog2_edge, hCat_edge, hGies_edge⟩ := joint_consts_edge B s hV
  apply (B.H_joint s).eq_zero
  rw [← hp0]
  apply (B.H_joint s).mv
  rintro (i | w)
  · rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · change (B.H_joint s).edge (Real.pi : ℂ) (Real.pi : ℂ); exact hPi_edge
    · change (B.H_joint s).edge (Real.log 2 : ℂ) (Real.log 2 : ℂ); exact hLog2_edge
    · change (B.H_joint s).edge (Catalan.catalanConstant : ℂ) (Catalan.catalanConstant : ℂ)
      exact hCat_edge
    · change (B.H_joint s).edge (Gieseking.giesekingConstant : ℂ) (Gieseking.giesekingConstant : ℂ)
      exact hGies_edge
    · omega
  · exact joint_Z_edge B C s w

def mkJointHoffmanActor : JointHoffmanActor :=
  let B := mkJointSwitchBundle
  let C := mkJointActorCore B
  ⟨C.act, C.chi_eq, joint_Z_rel B C⟩

end OAI.NumberTheory.Transcendence.Grand
