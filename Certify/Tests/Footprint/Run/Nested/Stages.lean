import Certify.Stages.Part
import Certify.Tests.Footprint.Run.Nested.Gen

#certify runs ".lake/build/certify-tests/footprint_run/nested/request.json"
#certify stages ".lake/build/certify-tests/footprint_run/nested/request.json"
#certify assembly ".lake/build/certify-tests/footprint_run/nested/request.json"
