import K5Data

namespace TSPK5

def edgeAt : Nat → Nat × Nat
  | 0 => (1, 2)
  | 1 => (1, 3)
  | 2 => (1, 4)
  | 3 => (2, 3)
  | 4 => (2, 4)
  | 5 => (3, 4)
  | _ => (0, 0)

def edgeMultiplicity (m : List Nat) (u v : Nat) : Nat :=
  match (List.range 6).find? (fun i =>
      let (a, b) := edgeAt i
      (u == a && v == b) || (u == b && v == a)) with
  | some i => m.getD i 0
  | none => 0

def incidentDegree (m : List Nat) (v : Nat) : Nat :=
  (List.range 6).foldl (fun total i =>
    let (u, w) := edgeAt i
    if u == v || w == v then total + m.getD i 0 else total) 0

def portOdd (m : List Nat) (v u : Nat) : Bool :=
  if v == 0 then incidentDegree m u % 2 == 1
  else if u == 0 then incidentDegree m v % 2 == 1
  else edgeMultiplicity m v u % 2 == 1

def portNeighbors (v : Nat) : List Nat :=
  (List.range 5).filter (fun u => u != v)

def maskAt (m : List Nat) (v : Nat) : Nat :=
  (List.range 4).foldl (fun mask i =>
    let u := (portNeighbors v).getD i 0
    if portOdd m v u then mask + 2 ^ i else mask) 0

def lowFourBitCount (mask : Nat) : Nat :=
  (List.range 4).foldl (fun count i =>
    if mask / (2 ^ i) % 2 == 1 then count + 1 else count) 0

def evenMask (mask : Nat) : Bool := lowFourBitCount mask % 2 == 0

def maskClass (mask : Nat) : Nat :=
  if mask == 3 || mask == 12 then 0
  else if mask == 5 || mask == 10 then 1
  else if mask == 6 || mask == 9 then 2
  else 3

def classMasks : Nat → Nat × Nat
  | 0 => (3, 12)
  | 1 => (5, 10)
  | 2 => (6, 9)
  | _ => (0, 15)

def maskCount (cert : Certificate) (v mask : Nat) : Nat :=
  cert.terms.foldl (fun count term =>
    if maskAt term.multiplicities v == mask then count + term.weight else count) 0

def classMass (cert : Certificate) (v j : Nat) : Nat :=
  let (a, b) := classMasks j
  maskCount cert v a + maskCount cert v b

def balancedAt (cert : Certificate) (v : Nat) : Bool :=
  (List.range 4).all (fun j =>
    let (a, b) := classMasks j
    maskCount cert v a == maskCount cert v b)

def inInvariantTriangle (cert : Certificate) (v distinguished : Nat) : Bool :=
  let masses := (List.range 4).map (classMass cert v)
  let d := cert.denominator
  masses.sum == d &&
    3 * (masses.getD distinguished 0 + masses.getD 3 0) == d &&
    (List.range 3).all (fun j =>
      j == distinguished ||
        3 * (masses.getD j 0 + masses.getD 3 0) >= d)

def rootClassCount (root j : Nat) : Nat :=
  if root == 0 then if j < 3 then 1 else 0
  else if root == 1 then if j == 1 then 2 else if j == 3 then 1 else 0
  else if j == 0 then 2 else if j == 3 then 1 else 0

def rootLaw (cert : Certificate) : Bool :=
  (List.range 4).all (fun j =>
    let (a, b) := classMasks j
    let target := cert.denominator * rootClassCount cert.root j
    6 * maskCount cert 0 a == target &&
      6 * maskCount cert 0 b == target)

def crossesCut (m : List Nat) (subset edgeIndex : Nat) : Bool :=
  let (u, v) := edgeAt edgeIndex
  let uInside := subset / (2 ^ (u - 1)) % 2 == 1
  let vInside := subset / (2 ^ (v - 1)) % 2 == 1
  m.getD edgeIndex 0 > 0 && (uInside != vInside)

def connectedSupport (m : List Nat) : Bool :=
  (List.range 14).all (fun i =>
    let subset := i + 1
    (List.range 6).any (crossesCut m subset))

def validTerm (term : Term) : Bool :=
  let m := term.multiplicities
  term.weight > 0 && m.length == 6 && m.all (fun q => q <= 2) &&
    connectedSupport m &&
    (List.range 5).all (fun v => evenMask (maskAt m v))

def totalWeight (cert : Certificate) : Nat :=
  (cert.terms.map (fun term => term.weight)).sum

def weightedUse (cert : Certificate) (edgeIndex : Nat) : Nat :=
  cert.terms.foldl (fun total term =>
    total + term.weight * term.multiplicities.getD edgeIndex 0) 0

def edgeBudgets (cert : Certificate) : Bool :=
  (List.range 6).all (fun i =>
    3 * weightedUse cert i <= 2 * cert.denominator)

def childLaws (cert : Certificate) : Bool :=
  (List.range 4).all (fun i =>
    let child := i + 1
    let distinguished := cert.labels.getD i 3
    distinguished < 3 && balancedAt cert child &&
      inInvariantTriangle cert child distinguished)

def validCertificate (cert : Certificate) : Bool :=
  cert.root < 3 && cert.labels.length == 4 &&
    cert.labels.all (fun j => j < 3) &&
    cert.denominator > 0 && cert.denominator % 6 == 0 &&
    totalWeight cert == cert.denominator &&
    cert.terms.all validTerm && rootLaw cert && childLaws cert && edgeBudgets cert

def allKeys : List (Nat × List Nat) :=
  (List.range 3).flatMap (fun root =>
    (List.range 3).flatMap (fun a =>
      (List.range 3).flatMap (fun b =>
        (List.range 3).flatMap (fun c =>
          (List.range 3).map (fun d => (root, [a, b, c, d]))))))

def certificateKeys : List (Nat × List Nat) :=
  certificates.map (fun cert => (cert.root, cert.labels))

theorem certificate_table_covers_all_243_inputs :
    certificateKeys = allKeys := by
  set_option maxRecDepth 100000 in
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every_certificate_is_valid : certificates.all validCertificate = true := by
  decide

theorem certificate_exists_for_every_input (key : Nat × List Nat)
    (hkey : key ∈ allKeys) :
    ∃ cert, cert ∈ certificates ∧
      (cert.root, cert.labels) = key ∧ validCertificate cert = true := by
  have hmem : key ∈ certificateKeys := by
    rw [certificate_table_covers_all_243_inputs]
    exact hkey
  change key ∈ certificates.map (fun cert => (cert.root, cert.labels)) at hmem
  obtain ⟨cert, hcert, hkeyEq⟩ := List.mem_map.mp hmem
  refine ⟨cert, hcert, hkeyEq, ?_⟩
  exact List.all_eq_true.mp every_certificate_is_valid cert hcert

#print axioms certificate_table_covers_all_243_inputs
#print axioms every_certificate_is_valid
#print axioms certificate_exists_for_every_input

end TSPK5
