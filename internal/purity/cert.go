package purity

import "probatio-ire/puritycore"

// PurityCertVersion is the canonical encoding version for inductive purity summary certificates.
const PurityCertVersion = puritycore.PurityCertVersion

// PurityCert is a deterministic, tamper-evident summary certificate for an analyzed Go symbol.
type PurityCert = puritycore.PurityCert
