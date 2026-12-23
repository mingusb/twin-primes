import {Server} from '@modelcontextprotocol/sdk/server/index.js';
import {StdioServerTransport} from '@modelcontextprotocol/sdk/server/stdio.js';
import {CallToolRequestSchema,ListToolsRequestSchema} from '@modelcontextprotocol/sdk/types.js';
import {catalog,call} from './api.mjs';
const server=new Server({name:'twin-primes',version:'1.0.0'},{capabilities:{tools:{}}});
server.setRequestHandler(ListToolsRequestSchema,async()=>({tools:catalog}));
server.setRequestHandler(CallToolRequestSchema,async req=>{
  try {
    const result=call(req.params.name,req.params.arguments);
    return {structuredContent:result,content:[{type:'text',text:JSON.stringify(result)}]};
  } catch(e) {
    return {isError:true,content:[{type:'text',text:String(e.message)}]};
  }
});
await server.connect(new StdioServerTransport());
