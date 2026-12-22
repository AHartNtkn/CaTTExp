From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlPArray ExtrOCamlPString.
From CaTT Require Import Dag Decode.
Set Extraction Output Directory "_ext".
Extraction "dag.ml" runCertQ.
