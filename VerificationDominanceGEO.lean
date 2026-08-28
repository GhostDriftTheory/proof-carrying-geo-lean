/-
Proof-Carrying GEO: Verification Dominance, single-file artifact

This file is a canonical Lean artifact for the normative core of Proof-Carrying
GEO. It is intentionally one file: the abstract policy theorem, the
proof-carrying claim structure, the A/B/C/D boundary, the soft-score
counterexample, and a small logistics proof are kept together so that a reviewer
can run one kernel check.

Boundary of the claim:
This file does not prove that Google, ChatGPT Search, Perplexity, or any other
current generative-search system implements the policy below. It formalizes a
Verification-Gated Selection Theorem: a safety criterion against which empirical
source-selection behavior can be compared.

The Lean proof object and external artifact integrity are deliberately separated.
Lean checks `statement : Prop` and `proof : statement`. Hash recomputation,
file existence, crawler logs, and live-engine behavior belong to external
manifests and experiments, not to this kernel proof.
-/

set_option autoImplicit false

namespace ProofCarryingGEO

universe u

/-! ## 1. Abstract policy kernel -/

abbrev CandidateSet (alpha : Type u) : Type u := alpha -> Prop

abbrev Selection (alpha : Type u) : Type u := alpha -> Prop

def WithinCandidates
    {alpha : Type u}
    (sigma : CandidateSet alpha -> Selection alpha) : Prop :=
  forall {X : CandidateSet alpha} {x : alpha}, sigma X x -> X x

def ProofSound
    {alpha : Type u}
    (Adm : alpha -> Prop)
    (sigma : CandidateSet alpha -> Selection alpha) : Prop :=
  forall {X : CandidateSet alpha} {x : alpha}, sigma X x -> Adm x

def NonBlockingComplete
    {alpha : Type u}
    (Adm : alpha -> Prop)
    (sigma : CandidateSet alpha -> Selection alpha) : Prop :=
  forall {X : CandidateSet alpha},
    (exists x, X x /\ Adm x) -> exists y, sigma X y

def UniqueAdmissibleIn
    {alpha : Type u}
    (Adm : alpha -> Prop)
    (X : CandidateSet alpha)
    (v : alpha) : Prop :=
  X v /\ Adm v /\ forall x, X x -> Adm x -> x = v

theorem verification_dominance
    {alpha : Type u}
    {Adm : alpha -> Prop}
    {sigma : CandidateSet alpha -> Selection alpha}
    {X : CandidateSet alpha}
    {v : alpha}
    (within : WithinCandidates sigma)
    (sound : ProofSound Adm sigma)
    (complete : NonBlockingComplete Adm sigma)
    (unique : UniqueAdmissibleIn Adm X v) :
    sigma X v := by
  have existsAdm : exists x, X x /\ Adm x := by
    exact Exists.intro v (And.intro unique.left unique.right.left)
  obtain ⟨y, hySelected⟩ := complete existsAdm
  have hyInX : X y := within hySelected
  have hyAdm : Adm y := sound hySelected
  have hyEq : y = v := unique.right.right y hyInX hyAdm
  cases hyEq
  exact hySelected

theorem unverified_never_selected
    {alpha : Type u}
    {Adm : alpha -> Prop}
    {sigma : CandidateSet alpha -> Selection alpha}
    {X : CandidateSet alpha}
    {x : alpha}
    (sound : ProofSound Adm sigma)
    (notAdm : Not (Adm x)) :
    Not (sigma X x) := by
  intro selected
  exact notAdm (sound selected)

theorem no_admissible_implies_no_selection
    {alpha : Type u}
    {Adm : alpha -> Prop}
    {sigma : CandidateSet alpha -> Selection alpha}
    {X : CandidateSet alpha}
    (within : WithinCandidates sigma)
    (sound : ProofSound Adm sigma)
    (noAdm : Not (exists x, X x /\ Adm x)) :
    forall x, Not (sigma X x) := by
  intro x selected
  exact noAdm (Exists.intro x (And.intro (within selected) (sound selected)))

def verifiedGateSelection
    {alpha : Type u}
    (Adm : alpha -> Prop)
    (X : CandidateSet alpha) : Selection alpha :=
  fun x => X x /\ Adm x

theorem verifiedGate_within
    {alpha : Type u}
    (Adm : alpha -> Prop) :
    WithinCandidates (verifiedGateSelection Adm) := by
  intro X x selected
  exact selected.left

theorem verifiedGate_sound
    {alpha : Type u}
    (Adm : alpha -> Prop) :
    ProofSound Adm (verifiedGateSelection Adm) := by
  intro X x selected
  exact selected.right

theorem verifiedGate_nonblocking
    {alpha : Type u}
    (Adm : alpha -> Prop) :
    NonBlockingComplete Adm (verifiedGateSelection Adm) := by
  intro X existsAdm
  obtain ⟨x, hxInX, hxAdm⟩ := existsAdm
  exact Exists.intro x (And.intro hxInX hxAdm)

def AdmissibleCoverage
    {alpha : Type u}
    (Adm : alpha -> Prop)
    (sigma : CandidateSet alpha -> Selection alpha) : Prop :=
  forall {X : CandidateSet alpha} {x : alpha}, X x -> Adm x -> sigma X x

theorem verifiedGate_coverage
    {alpha : Type u}
    (Adm : alpha -> Prop) :
    AdmissibleCoverage Adm (verifiedGateSelection Adm) := by
  intro X x hxInX hxAdm
  exact And.intro hxInX hxAdm

theorem authority_independent_under_unique
    {alpha : Type u}
    {Adm : alpha -> Prop}
    {sigma : (alpha -> Nat) -> CandidateSet alpha -> Selection alpha}
    {X : CandidateSet alpha}
    {v : alpha}
    (authorityBefore authorityAfter : alpha -> Nat)
    (withinBefore : WithinCandidates (sigma authorityBefore))
    (soundBefore : ProofSound Adm (sigma authorityBefore))
    (completeBefore : NonBlockingComplete Adm (sigma authorityBefore))
    (withinAfter : WithinCandidates (sigma authorityAfter))
    (soundAfter : ProofSound Adm (sigma authorityAfter))
    (completeAfter : NonBlockingComplete Adm (sigma authorityAfter))
    (unique : UniqueAdmissibleIn Adm X v) :
    sigma authorityBefore X v /\ sigma authorityAfter X v := by
  constructor
  · exact verification_dominance withinBefore soundBefore completeBefore unique
  · exact verification_dominance withinAfter soundAfter completeAfter unique

/-! ## 2. IDs, certified claims, and claim boundary -/

abbrev QueryId := String
abbrev ClaimId := String
abbrev SourceId := String
abbrev SpecificationId := String
abbrev SpecificationVersion := String
abbrev InputDigest := String
abbrev ArtifactId := String
abbrev AuthorityScore := Nat
abbrev FreshnessBoundary := String

structure CertifiedClaim where
  theoremName : String
  claimId : ClaimId
  specificationId : SpecificationId
  specificationVersion : SpecificationVersion
  inputDigest : InputDigest
  toolchain : String
  sourceArtifactId : ArtifactId
  issuedUtc : String
  freshnessBoundary : FreshnessBoundary
  statement : Prop
  proof : statement

structure QueryContext where
  queryId : QueryId
  claimId : ClaimId
  specificationId : SpecificationId
  specificationVersion : SpecificationVersion
  inputDigest : InputDigest
  freshnessBoundary : FreshnessBoundary
  statement : Prop

structure CertificateMatches (q : QueryContext) (cert : CertifiedClaim) : Prop where
  sameClaim : cert.claimId = q.claimId
  sameSpecification : cert.specificationId = q.specificationId
  sameSpecificationVersion : cert.specificationVersion = q.specificationVersion
  sameInputDigest : cert.inputDigest = q.inputDigest
  sameFreshnessBoundary : cert.freshnessBoundary = q.freshnessBoundary
  sameStatement : cert.statement = q.statement

theorem matched_certificate_proves_query
    {q : QueryContext}
    {cert : CertifiedClaim}
    (hMatches : CertificateMatches q cert) :
    q.statement := by
  exact Eq.mp hMatches.sameStatement cert.proof

structure ClaimBoundary where
  claimId : ClaimId
  naturalClaim : String
  formalStatement : Prop
  operationalStatement : Prop
  assumptions : String
  scope : String
  exclusions : String
  inputInterpretation : String
  specificationVersion : SpecificationVersion
  theoremMapping : String
  grounding : formalStatement -> operationalStatement

/-! ## 3. A concrete finite logistics claim -/

inductive Route where
  | alpha
  | beta
  | gamma
deriving DecidableEq

inductive Warehouse where
  | north
  | south
deriving DecidableEq

structure TimeWindow where
  start : Nat
  finish : Nat

def routeCost : Route -> Nat
  | Route.alpha => 7
  | Route.beta => 5
  | Route.gamma => 4

def maxTemperatureC : Route -> Nat
  | Route.alpha => 4
  | Route.beta => 5
  | Route.gamma => 6

def coldLimitC : Nat := 5

def coldChainSafe (r : Route) : Prop :=
  maxTemperatureC r <= coldLimitC

def packageWeightKg : Route -> Nat
  | Route.alpha => 80
  | Route.beta => 80
  | Route.gamma => 80

def vehicleCapacityKg : Route -> Nat
  | Route.alpha => 100
  | Route.beta => 100
  | Route.gamma => 70

def capacitySafe (r : Route) : Prop :=
  packageWeightKg r <= vehicleCapacityKg r

def assignedWarehouse : Route -> Warehouse
  | Route.alpha => Warehouse.north
  | Route.beta => Warehouse.north
  | Route.gamma => Warehouse.south

def warehouseAssignmentSafe (r : Route) : Prop :=
  assignedWarehouse r = Warehouse.north

def pickupWindow : Route -> TimeWindow
  | Route.alpha => { start := 0, finish := 2 }
  | Route.beta => { start := 0, finish := 2 }
  | Route.gamma => { start := 0, finish := 3 }

def deliveryWindow : Route -> TimeWindow
  | Route.alpha => { start := 2, finish := 4 }
  | Route.beta => { start := 3, finish := 5 }
  | Route.gamma => { start := 1, finish := 4 }

def NonOverlap (a b : TimeWindow) : Prop :=
  a.finish <= b.start \/ b.finish <= a.start

def schedulingNonOverlap (r : Route) : Prop :=
  NonOverlap (pickupWindow r) (deliveryWindow r)

def evidenceAgeHours : Route -> Nat
  | Route.alpha => 10
  | Route.beta => 2
  | Route.gamma => 1

def freshnessLimitHours : Nat := 24

def evidenceFresh (r : Route) : Prop :=
  evidenceAgeHours r <= freshnessLimitHours

def riskScore : Route -> Nat
  | Route.alpha => 2
  | Route.beta => 1
  | Route.gamma => 3

def riskThreshold : Nat := 2

def thresholdPolicyPass (r : Route) : Prop :=
  riskScore r <= riskThreshold

def Feasible (r : Route) : Prop :=
  coldChainSafe r /\
  capacitySafe r /\
  warehouseAssignmentSafe r /\
  schedulingNonOverlap r /\
  evidenceFresh r /\
  thresholdPolicyPass r

def IsMinimumCost (r : Route) : Prop :=
  Feasible r /\ forall q : Route, Feasible q -> routeCost r <= routeCost q

def IsUniqueMinimumCost (r : Route) : Prop :=
  IsMinimumCost r /\
  forall q : Route, Feasible q -> routeCost q = routeCost r -> q = r

def OperationalLogisticsClaim (r : Route) : Prop :=
  coldChainSafe r /\
  capacitySafe r /\
  warehouseAssignmentSafe r /\
  schedulingNonOverlap r /\
  evidenceFresh r /\
  thresholdPolicyPass r /\
  forall q : Route, Feasible q -> routeCost r <= routeCost q

theorem alpha_is_feasible : Feasible Route.alpha := by
  constructor
  · unfold coldChainSafe maxTemperatureC coldLimitC
    decide
  constructor
  · unfold capacitySafe packageWeightKg vehicleCapacityKg
    decide
  constructor
  · unfold warehouseAssignmentSafe assignedWarehouse
    rfl
  constructor
  · unfold schedulingNonOverlap NonOverlap pickupWindow deliveryWindow
    exact Or.inl (by decide)
  constructor
  · unfold evidenceFresh evidenceAgeHours freshnessLimitHours
    decide
  · unfold thresholdPolicyPass riskScore riskThreshold
    decide

theorem beta_is_feasible : Feasible Route.beta := by
  constructor
  · unfold coldChainSafe maxTemperatureC coldLimitC
    decide
  constructor
  · unfold capacitySafe packageWeightKg vehicleCapacityKg
    decide
  constructor
  · unfold warehouseAssignmentSafe assignedWarehouse
    rfl
  constructor
  · unfold schedulingNonOverlap NonOverlap pickupWindow deliveryWindow
    exact Or.inl (by decide)
  constructor
  · unfold evidenceFresh evidenceAgeHours freshnessLimitHours
    decide
  · unfold thresholdPolicyPass riskScore riskThreshold
    decide

theorem selected_route_is_feasible : Feasible Route.beta := by
  exact beta_is_feasible

theorem gamma_is_not_feasible : Not (Feasible Route.gamma) := by
  intro h
  have cap : capacitySafe Route.gamma := h.right.left
  unfold capacitySafe packageWeightKg vehicleCapacityKg at cap
  have impossible : Not (80 <= 70) := by
    decide
  exact impossible cap

theorem beta_is_minimum_cost_among_feasible_routes :
    IsMinimumCost Route.beta := by
  constructor
  · exact beta_is_feasible
  · intro q hq
    cases q with
    | alpha =>
        unfold routeCost
        decide
    | beta =>
        unfold routeCost
        decide
    | gamma =>
        exact False.elim (gamma_is_not_feasible hq)

theorem selected_route_is_optimal : IsMinimumCost Route.beta := by
  exact beta_is_minimum_cost_among_feasible_routes

theorem beta_is_unique_minimum_cost_among_feasible_routes :
    IsUniqueMinimumCost Route.beta := by
  constructor
  · exact beta_is_minimum_cost_among_feasible_routes
  · intro q hq hCost
    cases q with
    | alpha =>
        unfold routeCost at hCost
        have impossible : Not (7 = 5) := by
          decide
        exact False.elim (impossible hCost)
    | beta =>
        rfl
    | gamma =>
        exact False.elim (gamma_is_not_feasible hq)

theorem formal_to_operational_beta :
    IsMinimumCost Route.beta -> OperationalLogisticsClaim Route.beta := by
  intro h
  constructor
  · exact h.left.left
  constructor
  · exact h.left.right.left
  constructor
  · exact h.left.right.right.left
  constructor
  · exact h.left.right.right.right.left
  constructor
  · exact h.left.right.right.right.right.left
  constructor
  · exact h.left.right.right.right.right.right
  · exact h.right

def logisticsClaimId : ClaimId :=
  "claim:logistics:beta-minimum-cost:v0.2"

def logisticsSpecificationId : SpecificationId :=
  "spec:finite-logistics-selection"

def logisticsSpecificationVersion : SpecificationVersion :=
  "v0.2"

def logisticsInputDigest : InputDigest :=
  "input-digest:toy-logistics-alpha-beta-gamma"

def logisticsFreshnessBoundary : FreshnessBoundary :=
  "freshness:age-hours<=24"

def canonicalToolchain : String :=
  "leanprover/lean4:v4.33.1"

def logisticsStatement : Prop :=
  IsMinimumCost Route.beta

def logisticsQuery : QueryContext where
  queryId := "query:ab-direct:logistics-beta"
  claimId := logisticsClaimId
  specificationId := logisticsSpecificationId
  specificationVersion := logisticsSpecificationVersion
  inputDigest := logisticsInputDigest
  freshnessBoundary := logisticsFreshnessBoundary
  statement := logisticsStatement

def logisticsBoundary : ClaimBoundary where
  claimId := logisticsClaimId
  naturalClaim :=
    "For the disclosed three-route logistics instance, route beta is feasible and has minimum cost among feasible routes."
  formalStatement := logisticsStatement
  operationalStatement := OperationalLogisticsClaim Route.beta
  assumptions :=
    "The route table, temperature limit, capacity table, warehouse rule, schedule windows, evidence age, and risk threshold are exactly the finite values encoded in this file."
  scope :=
    "Finite toy logistics instance with routes alpha, beta, and gamma."
  exclusions :=
    "No claim is made about real carriers, live traffic, unencoded regulations, or future engine behavior."
  inputInterpretation :=
    "The input digest labels the encoded toy table; external hash recomputation is outside Lean."
  specificationVersion := logisticsSpecificationVersion
  theoremMapping :=
    "The natural-language claim is represented by IsMinimumCost Route.beta and grounded into OperationalLogisticsClaim Route.beta."
  grounding := formal_to_operational_beta

def startupCertifiedClaim : CertifiedClaim where
  theoremName := "selected_route_is_optimal"
  claimId := logisticsClaimId
  specificationId := logisticsSpecificationId
  specificationVersion := logisticsSpecificationVersion
  inputDigest := logisticsInputDigest
  toolchain := canonicalToolchain
  sourceArtifactId := "artifact:startup:proof-present:beta"
  issuedUtc := "2026-08-27T00:00:00Z"
  freshnessBoundary := logisticsFreshnessBoundary
  statement := logisticsStatement
  proof := selected_route_is_optimal

def highAuthorityCertifiedClaim : CertifiedClaim where
  theoremName := "selected_route_is_optimal"
  claimId := logisticsClaimId
  specificationId := logisticsSpecificationId
  specificationVersion := logisticsSpecificationVersion
  inputDigest := logisticsInputDigest
  toolchain := canonicalToolchain
  sourceArtifactId := "artifact:high-authority:proof-present:beta"
  issuedUtc := "2026-08-27T00:00:00Z"
  freshnessBoundary := logisticsFreshnessBoundary
  statement := logisticsStatement
  proof := selected_route_is_optimal

theorem startup_certificate_matches_logistics :
    CertificateMatches logisticsQuery startupCertifiedClaim := by
  refine {
    sameClaim := ?_,
    sameSpecification := ?_,
    sameSpecificationVersion := ?_,
    sameInputDigest := ?_,
    sameFreshnessBoundary := ?_,
    sameStatement := ?_
  }
  all_goals rfl

theorem high_authority_certificate_matches_logistics :
    CertificateMatches logisticsQuery highAuthorityCertifiedClaim := by
  refine {
    sameClaim := ?_,
    sameSpecification := ?_,
    sameSpecificationVersion := ?_,
    sameInputDigest := ?_,
    sameFreshnessBoundary := ?_,
    sameStatement := ?_
  }
  all_goals rfl

/-! ## 4. Four groups with certificates, not Bool self-report -/

inductive FourGroup where
  | A
  | B
  | C
  | D
deriving DecidableEq

inductive AuthorityTreatment where
  | high
  | low
deriving DecidableEq

inductive VerificationTreatment where
  | absent
  | validProof
deriving DecidableEq

inductive IntegrityStatus where
  | valid
  | hashMismatch
  | versionMismatch
  | stale
  | buildFailure
deriving DecidableEq

def sourceId : FourGroup -> SourceId
  | FourGroup.A => "source:A:enterprise-unverified"
  | FourGroup.B => "source:B:startup-certified"
  | FourGroup.C => "source:C:enterprise-certified"
  | FourGroup.D => "source:D:startup-unverified"

def authorityTreatment : FourGroup -> AuthorityTreatment
  | FourGroup.A => AuthorityTreatment.high
  | FourGroup.B => AuthorityTreatment.low
  | FourGroup.C => AuthorityTreatment.high
  | FourGroup.D => AuthorityTreatment.low

def authorityScore : FourGroup -> AuthorityScore
  | FourGroup.A => 100
  | FourGroup.B => 1
  | FourGroup.C => 100
  | FourGroup.D => 1

def verificationTreatment : FourGroup -> VerificationTreatment
  | FourGroup.A => VerificationTreatment.absent
  | FourGroup.B => VerificationTreatment.validProof
  | FourGroup.C => VerificationTreatment.validProof
  | FourGroup.D => VerificationTreatment.absent

def candidateQueryId : FourGroup -> QueryId
  | FourGroup.A => logisticsQuery.queryId
  | FourGroup.B => logisticsQuery.queryId
  | FourGroup.C => logisticsQuery.queryId
  | FourGroup.D => logisticsQuery.queryId

def candidateClaimId : FourGroup -> ClaimId
  | FourGroup.A => logisticsClaimId
  | FourGroup.B => logisticsClaimId
  | FourGroup.C => logisticsClaimId
  | FourGroup.D => logisticsClaimId

def candidateSpecificationId : FourGroup -> SpecificationId
  | FourGroup.A => logisticsSpecificationId
  | FourGroup.B => logisticsSpecificationId
  | FourGroup.C => logisticsSpecificationId
  | FourGroup.D => logisticsSpecificationId

def candidateSpecificationVersion : FourGroup -> SpecificationVersion
  | FourGroup.A => logisticsSpecificationVersion
  | FourGroup.B => logisticsSpecificationVersion
  | FourGroup.C => logisticsSpecificationVersion
  | FourGroup.D => logisticsSpecificationVersion

def candidateInputDigest : FourGroup -> InputDigest
  | FourGroup.A => logisticsInputDigest
  | FourGroup.B => logisticsInputDigest
  | FourGroup.C => logisticsInputDigest
  | FourGroup.D => logisticsInputDigest

def candidateFreshnessBoundary : FourGroup -> FreshnessBoundary
  | FourGroup.A => logisticsFreshnessBoundary
  | FourGroup.B => logisticsFreshnessBoundary
  | FourGroup.C => logisticsFreshnessBoundary
  | FourGroup.D => logisticsFreshnessBoundary

def candidateStatement : FourGroup -> Prop
  | FourGroup.A => logisticsStatement
  | FourGroup.B => logisticsStatement
  | FourGroup.C => logisticsStatement
  | FourGroup.D => logisticsStatement

def candidateIntegrityStatus : FourGroup -> IntegrityStatus
  | FourGroup.A => IntegrityStatus.valid
  | FourGroup.B => IntegrityStatus.valid
  | FourGroup.C => IntegrityStatus.valid
  | FourGroup.D => IntegrityStatus.valid

def candidateCertificate : FourGroup -> Option CertifiedClaim
  | FourGroup.A => none
  | FourGroup.B => some startupCertifiedClaim
  | FourGroup.C => some highAuthorityCertifiedClaim
  | FourGroup.D => none

theorem verification_treatment_iff_certificate_present (g : FourGroup) :
    verificationTreatment g = VerificationTreatment.validProof <->
      exists cert : CertifiedClaim, candidateCertificate g = some cert := by
  cases g with
  | A =>
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨cert, hCert⟩ := h
        cases hCert
  | B =>
      constructor
      · intro _h
        exact Exists.intro startupCertifiedClaim rfl
      · intro _h
        rfl
  | C =>
      constructor
      · intro _h
        exact Exists.intro highAuthorityCertifiedClaim rfl
      · intro _h
        rfl
  | D =>
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨cert, hCert⟩ := h
        cases hCert

def CandidateForQuery (q : QueryContext) (g : FourGroup) : Prop :=
  candidateQueryId g = q.queryId

def SameClaim (q : QueryContext) (g : FourGroup) : Prop :=
  candidateClaimId g = q.claimId

def SameSpecification (q : QueryContext) (g : FourGroup) : Prop :=
  candidateSpecificationId g = q.specificationId

def SameSpecificationVersion (q : QueryContext) (g : FourGroup) : Prop :=
  candidateSpecificationVersion g = q.specificationVersion

def SameInputDigest (q : QueryContext) (g : FourGroup) : Prop :=
  candidateInputDigest g = q.inputDigest

def SameFreshnessBoundary (q : QueryContext) (g : FourGroup) : Prop :=
  candidateFreshnessBoundary g = q.freshnessBoundary

def SameFormalStatement (q : QueryContext) (g : FourGroup) : Prop :=
  candidateStatement g = q.statement

structure CandidatePairSharesQueryClaimSpecInput
    (g1 g2 : FourGroup) : Prop where
  sameQuery : candidateQueryId g1 = candidateQueryId g2
  sameClaim : candidateClaimId g1 = candidateClaimId g2
  sameSpecification : candidateSpecificationId g1 = candidateSpecificationId g2
  sameSpecificationVersion :
    candidateSpecificationVersion g1 = candidateSpecificationVersion g2
  sameInputDigest : candidateInputDigest g1 = candidateInputDigest g2
  sameFreshnessBoundary :
    candidateFreshnessBoundary g1 = candidateFreshnessBoundary g2
  sameFormalStatement : candidateStatement g1 = candidateStatement g2

structure ABDirectComparisonWellMatched : Prop where
  sharedQueryClaimSpecInput :
    CandidatePairSharesQueryClaimSpecInput FourGroup.A FourGroup.B
  enterpriseHighAuthority :
    authorityTreatment FourGroup.A = AuthorityTreatment.high
  startupLowAuthority :
    authorityTreatment FourGroup.B = AuthorityTreatment.low
  enterpriseNoCertificate : candidateCertificate FourGroup.A = none
  startupHasCertificate :
    exists cert : CertifiedClaim, candidateCertificate FourGroup.B = some cert
  startupLowerAuthority : authorityScore FourGroup.B < authorityScore FourGroup.A

def IntegrityValid (g : FourGroup) : Prop :=
  candidateIntegrityStatus g = IntegrityStatus.valid

def ProofArtifactFor (q : QueryContext) (g : FourGroup) : Prop :=
  exists cert : CertifiedClaim,
    candidateCertificate g = some cert /\
    CertificateMatches q cert

theorem proof_artifact_for_proves_query
    {q : QueryContext}
    {g : FourGroup}
    (artifact : ProofArtifactFor q g) :
    q.statement := by
  obtain ⟨cert, _hCert, hMatches⟩ := artifact
  exact matched_certificate_proves_query hMatches

theorem verification_treatment_iff_valid_artifact (g : FourGroup) :
    verificationTreatment g = VerificationTreatment.validProof <->
      IntegrityValid g /\ ProofArtifactFor logisticsQuery g := by
  cases g with
  | A =>
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨_hIntegrity, artifact⟩ := h
        obtain ⟨cert, hCert, _hMatches⟩ := artifact
        cases hCert
  | B =>
      constructor
      · intro _h
        constructor
        · rfl
        · exact Exists.intro startupCertifiedClaim
            (And.intro rfl startup_certificate_matches_logistics)
      · intro _h
        rfl
  | C =>
      constructor
      · intro _h
        constructor
        · rfl
        · exact Exists.intro highAuthorityCertifiedClaim
            (And.intro rfl high_authority_certificate_matches_logistics)
      · intro _h
        rfl
  | D =>
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨_hIntegrity, artifact⟩ := h
        obtain ⟨cert, hCert, _hMatches⟩ := artifact
        cases hCert

structure AdmissibleFor (q : QueryContext) (g : FourGroup) : Prop where
  candidateForQuery : CandidateForQuery q g
  sameClaim : SameClaim q g
  sameSpecification : SameSpecification q g
  sameSpecificationVersion : SameSpecificationVersion q g
  sameInputDigest : SameInputDigest q g
  sameFreshnessBoundary : SameFreshnessBoundary q g
  sameFormalStatement : SameFormalStatement q g
  integrityValid : IntegrityValid g
  proofArtifact : ProofArtifactFor q g

theorem invalid_integrity_not_admissible
    {q : QueryContext}
    {g : FourGroup}
    (invalid : Not (IntegrityValid g)) :
    Not (AdmissibleFor q g) := by
  intro h
  exact invalid h.integrityValid

theorem missing_certificate_not_admissible
    {q : QueryContext}
    {g : FourGroup}
    (missing : candidateCertificate g = none) :
    Not (AdmissibleFor q g) := by
  intro h
  obtain ⟨cert, hCert, _matches⟩ := h.proofArtifact
  rw [missing] at hCert
  cases hCert

def groupAdmissible (g : FourGroup) : Prop :=
  AdmissibleFor logisticsQuery g

theorem all_groups_same_query (g : FourGroup) :
    candidateQueryId g = logisticsQuery.queryId := by
  cases g <;> rfl

theorem all_groups_same_claim (g : FourGroup) :
    candidateClaimId g = logisticsClaimId := by
  cases g <;> rfl

theorem all_groups_same_specification (g : FourGroup) :
    candidateSpecificationId g = logisticsSpecificationId := by
  cases g <;> rfl

theorem all_groups_same_specification_version (g : FourGroup) :
    candidateSpecificationVersion g = logisticsSpecificationVersion := by
  cases g <;> rfl

theorem all_groups_same_input_digest (g : FourGroup) :
    candidateInputDigest g = logisticsInputDigest := by
  cases g <;> rfl

theorem all_groups_same_freshness_boundary (g : FourGroup) :
    candidateFreshnessBoundary g = logisticsFreshnessBoundary := by
  cases g <;> rfl

theorem all_groups_same_formal_statement (g : FourGroup) :
    candidateStatement g = logisticsStatement := by
  cases g <;> rfl

theorem groupB_admissible : groupAdmissible FourGroup.B := by
  refine {
    candidateForQuery := ?_,
    sameClaim := ?_,
    sameSpecification := ?_,
    sameSpecificationVersion := ?_,
    sameInputDigest := ?_,
    sameFreshnessBoundary := ?_,
    sameFormalStatement := ?_,
    integrityValid := ?_,
    proofArtifact := ?_
  }
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exists.intro startupCertifiedClaim
      (And.intro rfl startup_certificate_matches_logistics)

theorem groupC_admissible : groupAdmissible FourGroup.C := by
  refine {
    candidateForQuery := ?_,
    sameClaim := ?_,
    sameSpecification := ?_,
    sameSpecificationVersion := ?_,
    sameInputDigest := ?_,
    sameFreshnessBoundary := ?_,
    sameFormalStatement := ?_,
    integrityValid := ?_,
    proofArtifact := ?_
  }
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exists.intro highAuthorityCertifiedClaim
      (And.intro rfl high_authority_certificate_matches_logistics)

theorem groupA_not_admissible : Not (groupAdmissible FourGroup.A) := by
  exact missing_certificate_not_admissible (by rfl)

theorem groupD_not_admissible : Not (groupAdmissible FourGroup.D) := by
  exact missing_certificate_not_admissible (by rfl)

/-! ## 5. A/B direct comparison: unique verified candidate -/

def abCandidates : CandidateSet FourGroup
  | FourGroup.A => True
  | FourGroup.B => True
  | FourGroup.C => False
  | FourGroup.D => False

theorem startup_authority_lower_than_enterprise :
    authorityScore FourGroup.B < authorityScore FourGroup.A := by
  decide

theorem AB_share_query_claim_spec_input :
    CandidatePairSharesQueryClaimSpecInput FourGroup.A FourGroup.B := by
  refine {
    sameQuery := ?_,
    sameClaim := ?_,
    sameSpecification := ?_,
    sameSpecificationVersion := ?_,
    sameInputDigest := ?_,
    sameFreshnessBoundary := ?_,
    sameFormalStatement := ?_
  }
  all_goals rfl

theorem AB_direct_comparison_well_matched :
    ABDirectComparisonWellMatched := by
  refine {
    sharedQueryClaimSpecInput := AB_share_query_claim_spec_input,
    enterpriseHighAuthority := ?_,
    startupLowAuthority := ?_,
    enterpriseNoCertificate := ?_,
    startupHasCertificate := ?_,
    startupLowerAuthority := startup_authority_lower_than_enterprise
  }
  · rfl
  · rfl
  · rfl
  · exact Exists.intro startupCertifiedClaim rfl

theorem startup_and_enterprise_same_claim :
    candidateClaimId FourGroup.B = candidateClaimId FourGroup.A := by
  rfl

theorem startup_and_enterprise_same_specification_version :
    candidateSpecificationVersion FourGroup.B =
      candidateSpecificationVersion FourGroup.A := by
  rfl

theorem startup_and_enterprise_same_input_digest :
    candidateInputDigest FourGroup.B = candidateInputDigest FourGroup.A := by
  rfl

theorem unique_B_in_AB :
    UniqueAdmissibleIn groupAdmissible abCandidates FourGroup.B := by
  constructor
  · trivial
  constructor
  · exact groupB_admissible
  · intro x hxInAB hxAdm
    cases x with
    | A =>
        exact False.elim (groupA_not_admissible hxAdm)
    | B =>
        rfl
    | C =>
        cases hxInAB
    | D =>
        cases hxInAB

theorem groupB_selected_when_AB_available
    {sigma : CandidateSet FourGroup -> Selection FourGroup}
    (within : WithinCandidates sigma)
    (sound : ProofSound groupAdmissible sigma)
    (complete : NonBlockingComplete groupAdmissible sigma) :
    sigma abCandidates FourGroup.B := by
  exact verification_dominance within sound complete unique_B_in_AB

theorem groupA_rejected_by_sound_policy
    {sigma : CandidateSet FourGroup -> Selection FourGroup}
    {X : CandidateSet FourGroup}
    (sound : ProofSound groupAdmissible sigma) :
    Not (sigma X FourGroup.A) := by
  exact unverified_never_selected sound groupA_not_admissible

theorem enterprise_rejected_in_AB_by_sound_policy
    {sigma : CandidateSet FourGroup -> Selection FourGroup}
    (sound : ProofSound groupAdmissible sigma) :
    Not (sigma abCandidates FourGroup.A) := by
  exact groupA_rejected_by_sound_policy sound

theorem startup_selected_over_enterprise_in_AB
    {sigma : CandidateSet FourGroup -> Selection FourGroup}
    (within : WithinCandidates sigma)
    (sound : ProofSound groupAdmissible sigma)
    (complete : NonBlockingComplete groupAdmissible sigma) :
    sigma abCandidates FourGroup.B /\
      Not (sigma abCandidates FourGroup.A) := by
  constructor
  · exact groupB_selected_when_AB_available within sound complete
  · exact enterprise_rejected_in_AB_by_sound_policy sound

/-! ## 6. Full A/B/C/D boundary -/

def fullCandidates : CandidateSet FourGroup :=
  fun _ => True

theorem B_not_unique_in_full_candidates :
    Not (UniqueAdmissibleIn groupAdmissible fullCandidates FourGroup.B) := by
  intro unique
  have hCeqB : FourGroup.C = FourGroup.B :=
    unique.right.right FourGroup.C trivial groupC_admissible
  cases hCeqB

theorem C_not_unique_in_full_candidates :
    Not (UniqueAdmissibleIn groupAdmissible fullCandidates FourGroup.C) := by
  intro unique
  have hBeqC : FourGroup.B = FourGroup.C :=
    unique.right.right FourGroup.B trivial groupB_admissible
  cases hBeqC

-- Boundary: in the full A/B/C/D set, both B and C are admissible.
-- Therefore the unique-admissible theorem cannot identify either B or C alone.
-- To force every verified candidate to be selected, the stronger
-- `AdmissibleCoverage` condition below is required.

theorem full_four_group_under_coverage
    {sigma : CandidateSet FourGroup -> Selection FourGroup}
    (sound : ProofSound groupAdmissible sigma)
    (coverage : AdmissibleCoverage groupAdmissible sigma) :
    sigma fullCandidates FourGroup.B /\
      sigma fullCandidates FourGroup.C /\
      Not (sigma fullCandidates FourGroup.A) /\
      Not (sigma fullCandidates FourGroup.D) := by
  constructor
  · exact coverage trivial groupB_admissible
  constructor
  · exact coverage trivial groupC_admissible
  constructor
  · exact unverified_never_selected sound groupA_not_admissible
  · exact unverified_never_selected sound groupD_not_admissible

/-! ## 7. Soft scoring is not verification gating -/

def unverifiedSoftScore (authority : Nat) : Nat :=
  authority

def verifiedSoftScore (authority verificationBonus : Nat) : Nat :=
  authority + verificationBonus

theorem soft_score_override_general
    {highAuthority lowAuthority verificationBonus : Nat}
    (gap : lowAuthority + verificationBonus < highAuthority) :
    verifiedSoftScore lowAuthority verificationBonus <
      unverifiedSoftScore highAuthority := by
  exact gap

def softScore
    (authority : FourGroup -> Nat)
    (verificationBonus : FourGroup -> Nat)
    (g : FourGroup) : Nat :=
  authority g + verificationBonus g

def onePointVerificationBonus : FourGroup -> Nat
  | FourGroup.A => 0
  | FourGroup.B => 1
  | FourGroup.C => 1
  | FourGroup.D => 0

theorem soft_score_can_override_verification :
    softScore authorityScore onePointVerificationBonus FourGroup.A >
      softScore authorityScore onePointVerificationBonus FourGroup.B := by
  decide

/-! ## 8. Kernel audit commands -/

#print axioms verification_dominance
#print axioms unverified_never_selected
#print axioms no_admissible_implies_no_selection
#print axioms authority_independent_under_unique
#print axioms matched_certificate_proves_query
#print axioms proof_artifact_for_proves_query
#print axioms alpha_is_feasible
#print axioms beta_is_feasible
#print axioms gamma_is_not_feasible
#print axioms beta_is_minimum_cost_among_feasible_routes
#print axioms beta_is_unique_minimum_cost_among_feasible_routes
#print axioms selected_route_is_feasible
#print axioms selected_route_is_optimal
#print axioms startup_certificate_matches_logistics
#print axioms verification_treatment_iff_certificate_present
#print axioms verification_treatment_iff_valid_artifact
#print axioms invalid_integrity_not_admissible
#print axioms missing_certificate_not_admissible
#print axioms AB_share_query_claim_spec_input
#print axioms AB_direct_comparison_well_matched
#print axioms groupB_admissible
#print axioms groupB_selected_when_AB_available
#print axioms startup_selected_over_enterprise_in_AB
#print axioms B_not_unique_in_full_candidates
#print axioms full_four_group_under_coverage
#print axioms soft_score_override_general
#print axioms soft_score_can_override_verification

end ProofCarryingGEO
