import Certify.Stages.Part
import Certify.Tests.Footprint.Run.Flat.Gen

#certify runs ".lake/build/certify-tests/footprint_run/flat/request.json"
#certify stages ".lake/build/certify-tests/footprint_run/flat/request.json"
#certify assembly ".lake/build/certify-tests/footprint_run/flat/request.json"
